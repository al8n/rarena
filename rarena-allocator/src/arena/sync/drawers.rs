//! What a thread keeps at hand: the blocks that it has freed last, in one drawer for each size class.
//!
//! The drawers of a shard lie beside its lock and not under it. They belong to the thread whose binding names the
//! shard, for as long as the word of the shard says `ACTIVE`. That thread gives the shard up with a release, and
//! whoever finds it `ABANDONED` takes it with an acquire. So the next one sees all that the last one has written, and
//! two threads never have the same drawers. For the pages, a block at hand is a used slot.

#[cfg(not(all(loom, test)))]
use core::cell::UnsafeCell;
use core::{alloc::Layout, marker::PhantomData, mem::MaybeUninit, ptr::NonNull};
#[cfg(all(loom, test))]
use loom::cell::UnsafeCell;

use super::{
  ArenaOptions, AtomicPtr, AtomicU64, AtomicUsize, Binding, CachePad128, Config, CountsOf, InnerOf,
  MetricsSnapshot, Ordering, Place, REMOTE_BUNDLE_FLAG, REMOTE_COUNTED_FLAG, REMOTE_NONE,
  RemoteLink, ShardEngine, SlotOf, StorageOf, SyncCell, SyncMetricsTracker, bundle,
  push_remote_chain, scrub, tls_binding,
};
use crate::arena::config::{ClassTable, LUT_LEN, LUT_NONE, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN};

const CLASSES: usize = MAX_SLAB_CLASSES;
/// The most blocks of a drawer, the baseline cap for medium classes, the target bytes for smaller
/// classes, and the most bytes that a drawer holds together.
pub(super) const MAX_SLOTS: usize = 256;
const MIN_SLOTS: usize = 64;
const SMALL_TARGET_BYTES: usize = 16 << 10;
const MAX_BYTES: usize = 64 << 10;
/// How many frees an unsharded thread waits after a shard refusal before asking again.
pub(super) const FREE_WAIT: usize = 64;
/// If the shard has no block for an empty drawer, or if a thread has given everything back, so many of the next
/// allocations ask for their own block alone. A look for more would be in vain, and cost as much again. Meanwhile no
/// drawer gets more places. So many frees end that as well, because some threads never allocate.
const REST: u8 = 64;

pub(super) type Block = MaybeUninit<NonNull<u8>>;

/// The drawer with this number. The map keeps it in the six low bits of the address of a descriptor, which is a
/// multiple of 64.
///
/// Drawer 0 never opens. It stands for everything that no thread keeps: blocks of other engines, pages of the shard
/// that threads share, a page that begins at a power of two, and the last class if there are 64.
#[inline(always)]
pub(super) fn drawer(number: usize) -> usize {
  number & (CLASSES - 1)
}

/// How many blocks of this size a drawer holds at most: `max(64, min(256, 16 KiB / size))`,
/// capped at `MAX_BYTES / size` (64 KiB).
const fn max_slots(size: usize) -> usize {
  let Some(max_by_bytes) = MAX_BYTES.checked_div(size) else {
    return 0;
  };
  let target = SMALL_TARGET_BYTES / size;
  let desired = if target > MAX_SLOTS {
    MAX_SLOTS
  } else if target < MIN_SLOTS {
    MIN_SLOTS
  } else {
    target
  };
  if max_by_bytes < desired {
    max_by_bytes
  } else {
    desired
  }
}

/// What the compiler knows of the drawers of a configuration.
struct Tables<C>(PhantomData<C>);

impl<C: Config> Tables<C> {
  /// The drawer for each size up to 8 KiB, in steps of a word. 0 if there is none.
  const DRAWERS: [u8; LUT_LEN] = {
    let mut table = ClassTable::<C>::LUT_SMALL;
    let mut at = 0;
    while at < LUT_LEN {
      table[at] = match table[at] {
        LUT_NONE => 0,
        class => (class as usize + 1) as u8 % CLASSES as u8,
      };
      at += 1;
    }
    table
  };

  /// The length of a slot in each drawer.
  const SLOT_SIZES: [usize; CLASSES] = {
    let mut table = [0; CLASSES];
    let mut class = 0;
    while class < C::SIZE_CLASSES.len() && class + 1 < CLASSES {
      table[class + 1] = C::SIZE_CLASSES[class];
      class += 1;
    }
    table
  };

  /// How many blocks each drawer holds at most.
  const PLACES: [usize; CLASSES] = {
    let mut table = Self::SLOT_SIZES;
    let mut row = 0;
    while row < CLASSES {
      table[row] = max_slots(table[row]);
      row += 1;
    }
    table
  };
}

/// The map of the granules: for each one that is a slab page, its descriptor and the number of its drawer.
#[derive(Clone, Copy)]
pub(super) struct SlabMap {
  data: NonNull<u8>,
  granules: usize,
  entries: NonNull<AtomicPtr<u8>>,
}

impl SlabMap {
  pub(super) fn new(at: Place) -> Option<Self> {
    Some(Self {
      // SAFETY: The prefix with the tables ends inside the region.
      data: unsafe { at.root.byte_add(at.metadata_bytes) },
      granules: at.num_data_granules as usize,
      entries: at.slab_map?,
    })
  }

  /// The number of the drawer for the block at `addr`, and the block with the provenance of the region.
  ///
  /// The block is live, so its page stays what it is. The word was written before the first block of the page was
  /// handed out, and whoever has the block has got it since. So a relaxed load is enough.
  #[inline(always)]
  pub(super) fn lookup<C: Config>(&self, addr: usize) -> Option<(usize, NonNull<u8>)> {
    let offset = addr.wrapping_sub(self.data.addr().get());
    let granule = offset >> C::GRANULE_SHIFT;
    if granule >= self.granules {
      return None;
    }
    // SAFETY: Each granule of the data has a word, and `offset` lies in the data.
    unsafe {
      let tag = self.entries.add(granule).as_ref().load(Ordering::Relaxed);
      Some((drawer(tag.addr()), self.data.byte_add(offset)))
    }
  }
}

/// What a thread counts of the blocks that it takes out of its drawers and puts there.
///
/// It alone writes. `stats` can read beside it, and finds each number as it was a moment ago.
pub trait Counts {
  fn new() -> Self;
  fn allocated(&self, requested: usize);
  fn freed(&self);
  fn add_to(&self, sum: &mut MetricsSnapshot);
}

/// Without metrics, nothing is counted.
impl Counts for () {
  #[inline(always)]
  fn new() -> Self {}
  #[inline(always)]
  fn allocated(&self, _requested: usize) {}
  #[inline(always)]
  fn freed(&self) {}
  #[inline(always)]
  fn add_to(&self, _sum: &mut MetricsSnapshot) {}
}

/// What [`DetailedMetrics`](crate::arena::DetailedMetrics) count here.
pub struct Events {
  allocations: AtomicU64,
  frees: AtomicU64,
  requested: AtomicU64,
}

impl Events {
  /// Two plain accesses. Nobody else writes, so nothing gets lost between them.
  #[inline]
  fn add(counter: &AtomicU64, n: u64) {
    let value = counter.load(Ordering::Relaxed);
    counter.store(value.wrapping_add(n), Ordering::Relaxed);
  }
}

impl Counts for Events {
  fn new() -> Self {
    Self {
      allocations: AtomicU64::new(0),
      frees: AtomicU64::new(0),
      requested: AtomicU64::new(0),
    }
  }

  #[inline]
  fn allocated(&self, requested: usize) {
    Self::add(&self.allocations, 1);
    Self::add(&self.requested, requested as u64);
  }

  #[inline]
  fn freed(&self) {
    Self::add(&self.frees, 1);
  }

  fn add_to(&self, sum: &mut MetricsSnapshot) {
    let read = |counter: &AtomicU64| counter.load(Ordering::Relaxed);
    sum.alloc_count = sum.alloc_count.saturating_add(read(&self.allocations));
    sum.dealloc_count = sum.dealloc_count.saturating_add(read(&self.frees));
    sum.bytes_requested_total = sum
      .bytes_requested_total
      .saturating_add(read(&self.requested));
  }
}

/// What only the owner of the drawers reads and writes.
struct Owner {
  /// Where each drawer is full.
  limits: [*mut Block; CLASSES],
  /// The drawers with room, one bit for each.
  open: u64,
  /// What the budget has granted, in bytes.
  room: usize,
  /// The last request of the budget that the owner has answered.
  seen: u64,
  /// How many more allocations ask for their own block alone. The drawers rest until this is 0.
  rest: u8,
  /// How many more blocks have to find a full drawer until the rest is over as well.
  frees: u8,
}

impl Owner {
  const fn new(limits: [*mut Block; CLASSES]) -> Self {
    Self {
      limits,
      open: 0,
      room: 0,
      seen: 0,
      rest: 0,
      frees: 0,
    }
  }

  /// See [`REST`].
  #[inline]
  fn let_rest(&mut self) {
    self.rest = REST;
    self.frees = REST;
  }
}

/// The drawers of one shard. What a free needs of the arena lies here as well.
#[repr(C, align(128))]
pub(super) struct Drawers<E> {
  map: SlabMap,
  zero_on_free: bool,
  #[cfg(rarena_asan_poison)]
  poison: bool,
  counts: E,
  /// Where the next block goes. Only the owner writes them. They are atomic because `stats` reads them beside it.
  tops: [AtomicPtr<Block>; CLASSES],
  bottoms: [*mut Block; CLASSES],
  owner: UnsafeCell<Owner>,
}

/// How many places the drawers of a thread have together. 0 if it has none.
pub(super) fn places<C: Config>(opts: &ArenaOptions) -> usize {
  if !tls_binding::ENABLED || !SyncCell::<C>::SLAB || !opts.thread_cache_enabled() {
    return 0;
  }
  let places: usize = C::SIZE_CLASSES
    .iter()
    .take(CLASSES - 1)
    .map(|&size| max_slots(size))
    .sum();
  // The places of the next thread begin in another cache line.
  places.next_multiple_of(align_of::<CachePad128<Block>>() / size_of::<Block>())
}

impl<E: Counts> Drawers<E> {
  /// # Safety
  /// At `first` there are `places::<C>(opts)` places, for this shard alone.
  pub(super) unsafe fn new<C: Config>(
    first: NonNull<Block>,
    map: SlabMap,
    at: Place,
    opts: &ArenaOptions,
  ) -> Self {
    let mut bottoms = [first.as_ptr(); CLASSES];
    let mut end = first;
    for (bottom, &size) in bottoms.iter_mut().skip(1).zip(C::SIZE_CLASSES) {
      *bottom = end.as_ptr();
      // SAFETY: `places` has added up the same numbers.
      end = unsafe { end.add(max_slots(size)) };
    }
    if opts.prefaults_everything() {
      // So that no thread meets a missing page when it takes its shard.
      let mut at = first;
      while at != end {
        // SAFETY: `at` is one of the places of this shard.
        unsafe {
          at.cast::<usize>().as_ptr().write_volatile(0);
          at = at.add(1);
        }
      }
    }
    #[cfg(not(rarena_asan_poison))]
    let _ = at;
    Self {
      map,
      zero_on_free: opts.memory().zero_on_free(),
      #[cfg(rarena_asan_poison)]
      poison: at.poison,
      counts: E::new(),
      tops: bottoms.map(AtomicPtr::new),
      bottoms,
      owner: UnsafeCell::new(Owner::new(bottoms)),
    }
  }

  /// # Safety
  /// The drawers belong to the caller: its binding names the shard, or it has made the abandoned shard `REAPING`, or
  /// it has the arena alone. No code of a user runs in `f`, so nothing in it comes back here.
  #[inline(always)]
  unsafe fn with_owner<R>(&self, f: impl FnOnce(&mut Owner) -> R) -> R {
    #[cfg(not(all(loom, test)))]
    // SAFETY: Nobody else reads or writes it, as the caller guarantees.
    unsafe {
      f(&mut *self.owner.get())
    }
    #[cfg(all(loom, test))]
    // SAFETY: As above. Loom checks that the owners come one after the other.
    self.owner.with_mut(|owner| unsafe { f(&mut *owner) })
  }

  #[inline(always)]
  fn len(&self, row: usize) -> usize {
    let i = drawer(row);
    let top = self.tops[i].load(Ordering::Relaxed);
    (top.addr() - self.bottoms[i].addr()) / size_of::<Block>()
  }

  /// How many blocks lie at hand, and how many bytes they have.
  pub(super) fn contents<C: Config>(&self) -> (usize, usize) {
    let mut count = 0;
    let mut bytes = 0;
    for (cls, &size) in C::SIZE_CLASSES.iter().take(CLASSES - 1).enumerate() {
      let n = self.len(cls + 1);
      count += n;
      bytes += n * size;
    }
    (count, bytes)
  }

  pub(super) fn counts(&self) -> &E {
    &self.counts
  }

  /// Forgets every block, for an arena that begins anew. Its threads keep their shards.
  ///
  /// # Safety
  /// The caller has the arena alone.
  pub(super) unsafe fn reset(&self) {
    // SAFETY: As the caller guarantees.
    unsafe {
      self.with_owner(|owner| {
        for (top, &bottom) in self.tops.iter().zip(&self.bottoms) {
          top.store(bottom, Ordering::Relaxed);
        }
        *owner = Owner::new(self.bottoms);
      })
    }
  }
}

/// How much the drawers of all threads may hold together.
///
/// A drawer pays for its places, and not for the blocks in them. What it cannot pay for are the pages that these
/// blocks hold.
pub(super) struct Budget {
  limit: usize,
  reserved: AtomicUsize,
  /// How many times a thread has asked the others to give back what they have at hand.
  pressure: AtomicU64,
  /// How many shards had been given up when a thread emptied their drawers last because it needed a shard or room.
  pub(super) flushed_at: AtomicUsize,
}

impl Budget {
  pub(super) fn new(data_bytes: usize) -> Self {
    Self {
      limit: data_bytes / 8,
      reserved: AtomicUsize::new(0),
      pressure: AtomicU64::new(0),
      flushed_at: AtomicUsize::new(0),
    }
  }

  pub(super) fn reset(&self) {
    self.reserved.store(0, Ordering::Relaxed);
    self.pressure.store(0, Ordering::Relaxed);
  }

  /// Asks the other threads to give back what they have at hand. Each one does when it finds a drawer empty or full.
  pub(super) fn request(&self) {
    self.pressure.fetch_add(1, Ordering::Relaxed);
  }

  /// Grants so many bytes if they are left. The numbers order nothing else, so everything here is relaxed.
  pub(super) fn grant(&self, bytes: usize) -> bool {
    let mut now = self.reserved.load(Ordering::Relaxed);
    while bytes <= self.limit.saturating_sub(now) {
      match self.reserved.compare_exchange_weak(
        now,
        now + bytes,
        Ordering::Relaxed,
        Ordering::Relaxed,
      ) {
        Ok(_) => return true,
        Err(actual) => now = actual,
      }
    }
    false
  }
}

impl<E: Counts> Drawers<E> {
  /// How many places a drawer has now. None if it is closed.
  #[inline]
  fn cap(&self, owner: &Owner, row: usize) -> usize {
    let row = drawer(row);
    (owner.limits[row].addr() - self.bottoms[row].addr()) / size_of::<Block>()
  }

  /// Doubles the places of a drawer if the budget has room for that, and returns how many there are. The room of
  /// threads that have ended is there for others.
  #[inline]
  fn grow<C: Config>(&self, cell: &SyncCell<'_, C>, owner: &mut Owner, row: usize) -> usize {
    let row = drawer(row);
    let (sizes, places) = (&Tables::<C>::SLOT_SIZES, &Tables::<C>::PLACES);
    let cap = self.cap(owner, row);
    let next = (2 * cap).max(4).min(places[row]);
    if next > cap {
      let bytes = (next - cap) * sizes[row];
      let budget = &cell.budget.0;
      if budget.grant(bytes) || cell.flush_abandoned_drawers_once() && budget.grant(bytes) {
        // SAFETY: A drawer has so many places in memory.
        owner.limits[row] = unsafe { self.bottoms[row].add(next) };
        owner.open |= 1 << row;
        owner.room += bytes;
        return next;
      }
    }
    cap
  }

  /// Gives back all blocks of a drawer but the `keep` that came last. The caller holds the lock of the shard.
  ///
  /// If the whole drawer belongs to other shards, nothing stays. The thread frees what others allocate, so the rest
  /// would only follow a little later, with a second exchange.
  ///
  /// Blocks of the own shard go back into their pages, those that lie one behind the other in the same page together.
  /// Blocks of another shard go onto its stack, all of them at once.
  fn flush<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    idx: u16,
    inner: &mut InnerOf<C>,
    row: usize,
    keep: usize,
  ) {
    let row = drawer(row);
    let bottom = self.bottoms[row];
    let len = self.len(row);
    let mut go = len - keep;
    // SAFETY: The first `len` places hold blocks, and nobody else has the drawer.
    let blocks = unsafe { core::slice::from_raw_parts_mut(bottom.cast::<NonNull<u8>>(), go) };
    let owner = |block: NonNull<u8>| {
      let off = block.addr().get() - cell.region_root_addr;
      let (_, entry) = cell.load_pagemap_for_off(off)?;
      Some(entry.owner_shard())
    };
    let mut foreign = 0;
    let mut i = 0;
    while i < go {
      let addr = blocks[i].addr().get();
      let mut end = i + 1;
      while end < go && (blocks[end].addr().get() ^ addr) >> C::GRANULE_SHIFT == 0 {
        end += 1;
      }
      let off = addr - cell.region_root_addr;
      if let Some((_, entry)) = cell.load_pagemap_for_off(off)
        && entry.owner_shard() == idx
      {
        // SAFETY: These are used slots of one page, so its descriptor and its owner are still the same. The caller
        // holds the lock of the owner. `i < end <= go`.
        unsafe {
          inner.engine.slab.return_run(
            &cell.pool.0,
            &cell.slab_empty_page_cache_limit,
            entry.desc_id(),
            blocks
              .get_unchecked(i..end)
              .iter()
              .map(|block| block.addr().get()),
          )
        };
      } else {
        // SAFETY: `foreign <= i`, so this moves the blocks down, over places that have been read.
        unsafe {
          let first = blocks.as_mut_ptr();
          first.add(i).copy_to(first.add(foreign), end - i);
        }
        foreign += end - i;
      }
      i = end;
    }

    // SAFETY: As above. The loop has moved nothing if all of these blocks belong to others.
    let blocks = unsafe { core::slice::from_raw_parts_mut(bottom.cast::<NonNull<u8>>(), len) };
    if foreign == go
      // SAFETY: `go <= len`.
      && unsafe { blocks.get_unchecked(go..) }
        .iter()
        .all(|&block| owner(block) != Some(idx))
    {
      go = len;
      foreign = len;
    }

    // The blocks of others are at the front now. Each turn moves those that belong to the shard of the last one to
    // the end, and sends them away.
    while foreign != 0 {
      // SAFETY: `foreign` has only gone down since the blocks were moved.
      let blocks = unsafe { blocks.get_unchecked_mut(..foreign) };
      let target = owner(blocks[foreign - 1]);
      let mut at = foreign - 1;
      let mut start = at;
      let places = blocks.as_mut_ptr();
      while at != 0 {
        at -= 1;
        // SAFETY: Each step back moves one block at most, so `at <= start < foreign`.
        unsafe {
          if owner(places.add(at).read()) == target {
            start -= 1;
            places.add(at).swap(places.add(start));
          }
        }
      }
      let slot = target.and_then(|target| cell.shards.as_slice().get(target as usize));
      if let Some(slot) = slot {
        // SAFETY: `start < foreign`. These blocks belong to the shard of `slot`, and nobody else knows them.
        unsafe { self.send(cell, slot, row, blocks.get_unchecked(start..)) };
      }
      foreign = start;
    }
    // SAFETY: `len` blocks lay here, and `go` of them have gone.
    unsafe {
      bottom.add(go).copy_to(bottom, len - go);
      self.tops[row].store(bottom.add(len - go), Ordering::Relaxed);
    }
  }

  /// Gives blocks of a drawer back to the shard that they belong to, with one exchange for all of them.
  ///
  /// The first one names the others, or as many as it has room for, and the next one the next. See [`bundle`].
  ///
  /// # Safety
  /// They are used slots of pages of this shard, and belong to the caller alone.
  unsafe fn send<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    slot: &SlotOf<C>,
    row: usize,
    blocks: &[NonNull<u8>],
  ) {
    let offset = |block: NonNull<u8>| block.addr().get() - cell.region_root_addr;
    let sizes = &Tables::<C>::SLOT_SIZES;
    let size = sizes[drawer(row)];
    let room = bundle::room(size, cell.unit_shift);
    let (mut first, mut last) = (REMOTE_NONE, REMOTE_NONE);
    let mut rest = blocks;
    while let Some((&head, behind)) = rest.split_first() {
      // SAFETY: The first number is not above the length.
      let (named, behind) = unsafe { behind.split_at_unchecked(room.min(behind.len())) };
      rest = behind;
      #[cfg(rarena_asan_poison)]
      if self.poison {
        let len = if named.is_empty() {
          size
        } else {
          bundle::len(named.len())
        };
        // SAFETY: The slot belongs to this thread. Whoever takes it out of the stack poisons it again.
        unsafe { crate::arena::slab::unpoison_slot(head, len) };
      }
      let mut link = offset(head);
      if first == REMOTE_NONE {
        last = link;
      } else {
        // SAFETY: The slot belongs to this thread until the chain is pushed.
        unsafe { RemoteLink::of(cell.usable_base, link).write(RemoteLink::new(first)) };
      }
      if !named.is_empty() {
        let names = named
          .iter()
          .map(|&block| (offset(block) >> cell.unit_shift) as u32);
        // SAFETY: As above, and the slot has room for so many. Its pointer is good for the whole slot.
        unsafe { bundle::write(head, names) };
        link |= REMOTE_BUNDLE_FLAG;
      }
      first = if SyncCell::<C>::METRICS_ENABLED {
        link | REMOTE_COUNTED_FLAG
      } else {
        link
      };
    }
    if first != REMOTE_NONE {
      // SAFETY: `last` was the first one that had no link, and the others lead there. Nobody else knows them.
      unsafe { push_remote_chain(slot, cell.usable_base, first, last) };
    }
  }

  /// Closes all drawers, and gives back their blocks and their room. The caller holds the lock of the shard.
  fn empty<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    owner: &mut Owner,
    idx: u16,
    inner: &mut InnerOf<C>,
  ) {
    while owner.open != 0 {
      let row = drawer(owner.open.trailing_zeros() as usize);
      owner.open &= owner.open - 1;
      if self.len(row) != 0 {
        self.flush(cell, idx, inner, row, 0);
      }
      owner.limits[row] = self.bottoms[row];
    }
    if owner.room != 0 {
      cell
        .budget
        .0
        .reserved
        .fetch_sub(owner.room, Ordering::Relaxed);
      owner.room = 0;
    }
    owner.seen = cell.budget.0.pressure.load(Ordering::Relaxed);
  }

  /// Empties the drawers of a thread that has given its shard up.
  ///
  /// # Safety
  /// The caller holds the lock of the shard, and has made the abandoned shard `REAPING`, with an acquire. It stores
  /// the next state after this, with a release.
  pub(super) unsafe fn reap<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    idx: u16,
    inner: &mut InnerOf<C>,
  ) {
    // SAFETY: Nobody can take a shard that says `REAPING`.
    unsafe {
      self.with_owner(|owner| {
        self.empty(cell, owner, idx, inner);
        owner.rest = 0;
      })
    }
  }

  /// Gives everything back if another thread has asked for it since the last time.
  ///
  /// Only an empty or a full drawer leads here. So a thread that never finds one keeps what it has.
  #[inline(always)]
  fn yield_room<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    owner: &mut Owner,
    idx: u16,
    slot: &SlotOf<C>,
  ) -> bool {
    let pressure = cell.budget.0.pressure.load(Ordering::Relaxed);
    if owner.seen == pressure {
      return false;
    }
    owner.seen = pressure;
    if owner.room == 0 {
      return false;
    }
    slot.lock.with(|inner| self.empty(cell, owner, idx, inner));
    owner.let_rest();
    true
  }

  /// Takes half a drawer of blocks from the shard, and returns one of them.
  #[inline(never)]
  fn refill<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    owner: &mut Owner,
    bound: Binding,
    row: usize,
    layout: Layout,
  ) -> Option<NonNull<u8>> {
    let slot = cell.shards.as_slice().get(bound.shard() as usize)?;
    if self.yield_room(cell, owner, bound.shard(), slot) || owner.rest != 0 {
      owner.rest = owner.rest.saturating_sub(1);
      return None;
    }
    let row = drawer(row);
    let want = self.grow(cell, owner, row).div_ceil(2);
    if want == 0 {
      return None;
    }
    let bottom = self.bottoms[row];
    // SAFETY: The drawer is empty, and has at least `want` places.
    let out = unsafe { core::slice::from_raw_parts_mut(bottom, want) };
    let n = slot.lock.with(|inner| {
      cell.drain_remote(slot, inner, cell.remote_drain_batch as usize);
      let cls = row - 1;
      let mut n = inner.engine.slab.take_many(cls, out);
      if n == 0 {
        cell.drain_remote(slot, inner, usize::MAX);
        n = inner.engine.slab.take_many(cls, out);
      }
      if n == 0
        && let Ok(block) = inner.engine.slab.allocate_fresh(
          &cell.pool.0,
          bound.generation(),
          bound.shard(),
          layout,
          false,
        )
      {
        out[0].write(block.cast());
        n = 1 + inner.engine.slab.take_many(cls, &mut out[1..]);
      }
      n
    });
    if n == 0 {
      owner.let_rest();
      return None;
    }
    // The last block in the drawer is the first one out, and new slots go out in the order of their addresses.
    // SAFETY: The shard has written `n` places.
    unsafe {
      out.get_unchecked_mut(..n).reverse();
      let top = bottom.add(n - 1);
      self.tops[row].store(top, Ordering::Relaxed);
      Some(top.read().assume_init())
    }
  }

  /// Makes a place in a full drawer: with more room, or without its older half or all of it, see `flush`. `false` if
  /// the drawer stays closed.
  #[inline(never)]
  fn make_room<C: Config>(
    &self,
    cell: &SyncCell<'_, C>,
    owner: &mut Owner,
    idx: u16,
    row: usize,
  ) -> bool {
    let Some(slot) = cell.shards.as_slice().get(idx as usize) else {
      return false;
    };
    if self.yield_room(cell, owner, idx, slot) {
      return false;
    }
    let cap = if owner.rest == 0 {
      self.grow(cell, owner, row)
    } else {
      owner.frees = owner.frees.saturating_sub(1);
      if owner.frees == 0 {
        owner.rest = 0;
      }
      self.cap(owner, row)
    };
    if cap == 0 {
      return false;
    }
    if self.len(row) == cap {
      slot
        .lock
        .with(|inner| self.flush(cell, idx, inner, row, cap / 2));
    }
    true
  }
}

type DrawersOf<C> = Drawers<CountsOf<StorageOf<C>>>;

impl<C: Config> SyncCell<'_, C> {
  /// The drawers of a binding.
  ///
  /// # Safety
  /// `bound` is what this thread has in this arena now.
  #[inline(always)]
  unsafe fn drawers_of(&self, bound: Binding) -> Option<&DrawersOf<C>> {
    // SAFETY: As the caller guarantees.
    Some(unsafe { self.drawers_at(bound.drawers?) })
  }

  /// The drawers at the address that a binding has.
  ///
  /// # Safety
  /// It is the binding that this thread has in this arena now.
  #[inline(always)]
  unsafe fn drawers_at(&self, drawers: NonNull<u8>) -> &DrawersOf<C> {
    // SAFETY: The binding belongs to this arena. So the address is that of drawers of this type, which neither move
    // nor go before the arena does. No ID of an arena is given twice, so it is not that of an arena before this one.
    unsafe { drawers.cast::<DrawersOf<C>>().as_ref() }
  }

  /// Whether a caller takes the short way first. Metrics and the marks of the address sanitizer are more than that.
  const SHORT_WAY: bool = Self::SLAB && !Self::METRICS_ENABLED && !cfg!(rarena_asan_poison);

  /// The short way to a block: takes the one that was freed last in its class. `None` if there is none at hand, or if
  /// it needs a longer look.
  ///
  /// It calls nothing, so it can be a part of the caller.
  #[inline(always)]
  pub(super) fn take_at_hand(&self, layout: Layout, zeroed: bool) -> Option<NonNull<[u8]>> {
    if !Self::SHORT_WAY || layout.align() > MIN_GUARANTEED_ALIGN || layout.size() > 8192 {
      return None;
    }
    let drawers = tls_binding::drawers(self.arena_id)?;
    // SAFETY: The binding was read just now.
    let drawers = unsafe { self.drawers_at(drawers) };
    let word =
      (layout.size() + (MIN_GUARANTEED_ALIGN - 1)) >> MIN_GUARANTEED_ALIGN.trailing_zeros();
    let table = &Tables::<C>::DRAWERS;
    let row = drawer(table.get(word).copied()? as usize);
    // SAFETY: The binding names these drawers, and nothing is called here.
    let block = unsafe {
      drawers.with_owner(
        #[inline(always)]
        |_| {
          let top = drawers.tops[row].load(Ordering::Relaxed);
          if top == drawers.bottoms[row] {
            return None;
          }
          let next = top.sub(1);
          drawers.tops[row].store(next, Ordering::Relaxed);
          Some(next.read().assume_init())
        },
      )
    }?;
    let sizes = &Tables::<C>::SLOT_SIZES;
    let size = sizes[row];
    if zeroed {
      // SAFETY: The slot has just left the drawer, and has `size` bytes.
      unsafe { block.as_ptr().write_bytes(0, size) };
    }
    Some(NonNull::slice_from_raw_parts(block, size))
  }

  /// The short way for a free: puts the block into the drawer of its class. `false` leaves it to the caller.
  ///
  /// It calls nothing either.
  ///
  /// # Safety
  /// `addr` is that of a live block, which its owner gives up if this succeeds. One of `Global` does not lie in the
  /// region, and the page that one without bytes can point to has no drawer. Both stay with the caller.
  #[inline(always)]
  pub(super) unsafe fn put_at_hand(&self, addr: usize) -> bool {
    if !Self::SHORT_WAY {
      return false;
    }
    let Some(map) = self.fast_put_map else {
      return false;
    };
    let Some(drawers) = tls_binding::drawers(self.arena_id) else {
      return false;
    };
    let Some((row, block)) = map.lookup::<C>(addr) else {
      return false;
    };
    // SAFETY: The binding was read just now.
    let drawers = unsafe { self.drawers_at(drawers) };
    // SAFETY: The binding names these drawers, and nothing is called here. Drawer 0 is always full.
    unsafe {
      drawers.with_owner(
        #[inline(always)]
        |owner| {
          let top = drawers.tops[row].load(Ordering::Relaxed);
          if top == owner.limits[row] {
            return false;
          }
          top.write(MaybeUninit::new(block));
          drawers.tops[row].store(top.add(1), Ordering::Relaxed);
          true
        },
      )
    }
  }

  /// Takes a block out of the drawer of its class, which takes some from the shard if it is empty.
  ///
  /// # Safety
  /// `bound` is what this thread has in this arena now.
  #[inline(always)]
  pub(super) unsafe fn take_cached<const RECORD: bool>(
    &self,
    bound: Binding,
    layout: Layout,
    zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: As the caller promises.
    let drawers = unsafe { self.drawers_of(bound) }?;
    let cls = ClassTable::<C>::class_for(layout.size(), layout.align())?;
    let row = drawer(cls + 1);
    if row == 0 {
      return None;
    }
    let sizes = &Tables::<C>::SLOT_SIZES;
    let size = sizes[row];
    // SAFETY: The binding names these drawers. Neither the shard nor the pool calls code of a user.
    let block = unsafe {
      drawers.with_owner(|owner| {
        let row = drawer(row);
        let top = drawers.tops[row].load(Ordering::Relaxed);
        if top == drawers.bottoms[row] {
          return drawers.refill(self, owner, bound, row, layout);
        }
        let next = top.sub(1);
        drawers.tops[row].store(next, Ordering::Relaxed);
        Some(next.read().assume_init())
      })
    }?;
    #[cfg(rarena_asan_poison)]
    if drawers.poison {
      // SAFETY: The slot has just left the drawer.
      unsafe { crate::arena::slab::unpoison_slot(block, size) };
    }
    if zeroed {
      // SAFETY: The slot has just left the drawer, and has `size` bytes.
      unsafe { block.as_ptr().write_bytes(0, size) };
    }
    if RECORD && Self::METRICS_ENABLED {
      drawers.counts.allocated(layout.size());
      self.global_metrics.add_live(size);
    }
    Some(NonNull::slice_from_raw_parts(block, size))
  }

  /// Puts a block into the drawer of its class, and returns the length of its slot. `None` leaves it to the caller.
  ///
  /// # Safety
  /// `bound` is what this thread has in this arena now. `addr` is that of a live block of the region, which its owner
  /// gives up if this succeeds.
  #[inline(always)]
  pub(super) unsafe fn put_cached<const RECORD: bool>(
    &self,
    bound: Binding,
    addr: usize,
  ) -> Option<usize> {
    // SAFETY: As the caller promises.
    let drawers = unsafe { self.drawers_of(bound) }?;
    let (row, block) = drawers.map.lookup::<C>(addr)?;
    if row == 0 {
      return None;
    }
    let sizes = &Tables::<C>::SLOT_SIZES;
    let size = sizes[drawer(row)];
    // SAFETY: The binding names these drawers, and no code of a user runs here. The map says how long the slot is,
    // and the caller gives it up.
    unsafe {
      drawers.with_owner(|owner| {
        let row = drawer(row);
        let mut top = drawers.tops[row].load(Ordering::Relaxed);
        if top == owner.limits[row] {
          if !drawers.make_room(self, owner, bound.shard(), row) {
            return None;
          }
          top = drawers.tops[row].load(Ordering::Relaxed);
        }
        if drawers.zero_on_free {
          scrub(block, size);
        }
        #[cfg(rarena_asan_poison)]
        if drawers.poison {
          crate::arena::slab::poison_slot(block, size);
        }
        top.write(MaybeUninit::new(block));
        drawers.tops[row].store(top.add(1), Ordering::Relaxed);
        Some(())
      })
    }?;
    if RECORD && Self::METRICS_ENABLED {
      self.global_metrics.sub_live(size);
      drawers.counts.freed();
    }
    Some(size)
  }

  /// Gives back what this thread has at hand, and returns how many bytes of pages went to the pool with that. `None`
  /// if it has no room for blocks at all.
  ///
  /// If `rest`, the arena is short of memory. Then the drawers stay closed for a while. Otherwise a full arena would
  /// fill and empty them for each block that it refuses.
  pub(super) fn empty_own(&self, rest: bool) -> Option<usize> {
    let bound = self.peek_shard()?;
    // SAFETY: The binding was read just now.
    let drawers = unsafe { self.drawers_of(bound) }?;
    let slot = self.shards.as_slice().get(bound.shard() as usize)?;
    // SAFETY: As above, and nothing here calls code of a user.
    unsafe {
      drawers.with_owner(|owner| {
        if rest {
          owner.let_rest();
        }
        if owner.room == 0 {
          return None;
        }
        slot.lock.with(|inner| {
          let before = inner.engine.slab.slab_bytes();
          drawers.empty(self, owner, bound.shard(), inner);
          if rest {
            inner.engine.slab.trim(&self.pool.0, 0);
          }
          Some(before - inner.engine.slab.slab_bytes())
        })
      })
    }
  }
}

#[cfg(all(test, feature = "std"))]
mod tests;
