//! A spike, not for a release: ways for a thread to allocate from a shared arena without a lock and
//! without thread-local storage for each block.
//!
//! - A [`ThreadHandle`] without drawers owns a shard alone (S1). It holds the lock of the shard for its
//!   whole life, which is the cheapest sound way to measure a shard without a lock. Whoever else wants
//!   that lock waits, so nobody may ask the arena for its statistics meanwhile.
//! - With drawers (S2), it keeps freed blocks of each size class, whoever had them, and hands the last
//!   one out again. Only a full or an empty drawer goes to the shards, with half of its blocks.
//! - [`Threaded`] finds the drawers in thread-local storage (S3).

#![allow(
  missing_docs,
  clippy::undocumented_unsafe_blocks,
  clippy::missing_safety_doc,
  clippy::mut_from_ref,
  clippy::new_without_default,
  reason = "a spike"
)]

use core::cell::{Cell, UnsafeCell};
use std::{boxed::Box, vec::Vec};

use super::*;
use crate::mem::config::{ClassTable, LUT_NONE, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN};

/// The most blocks of a drawer.
const SLOTS: usize = 64;
/// The largest block that has a drawer.
const LARGEST: usize = 8192;

/// How a handle works.
pub trait Way: 'static {
  /// The bytes that a drawer holds at most. 0: there are no drawers.
  const BYTES: usize;
  /// Whether a free finds the class in the map of the granules. Otherwise the layout tells it.
  const BY_MAP: bool;
  /// Whether the handle holds the lock of its shard for its whole life.
  const HELD: bool;
  /// Whether slots that lie in one page, one behind the other in the drawer, go back together.
  const RUNS: bool = false;
}

/// Drawers of up to 64 KiB with the map, and with runs.
pub struct InRuns;

impl Way for InRuns {
  const BYTES: usize = 65536;
  const BY_MAP: bool = true;
  const HELD: bool = false;
  const RUNS: bool = true;
}

pub struct Drawered<const BYTES: usize, const BY_MAP: bool, const HELD: bool>;

impl<const BYTES: usize, const BY_MAP: bool, const HELD: bool> Way
  for Drawered<BYTES, BY_MAP, HELD>
{
  const BYTES: usize = BYTES;
  const BY_MAP: bool = BY_MAP;
  const HELD: bool = HELD;
}

struct Tables<C, W>(PhantomData<(C, W)>);

impl<C: Config, W: Way> Tables<C, W> {
  /// The class of each size, in steps of 8 bytes.
  const CLASS: [u8; LARGEST / 8 + 1] = {
    let mut table = [LUT_NONE; LARGEST / 8 + 1];
    let mut k = 1;
    while k < table.len() {
      let mut cls = 0;
      while cls < C::SIZE_CLASSES.len() {
        if C::SIZE_CLASSES[cls] >= 8 * k {
          table[k] = cls as u8;
          break;
        }
        cls += 1;
      }
      k += 1;
    }
    table
  };

  /// How many blocks a drawer holds: an even number, and at least 4.
  const CAP: [u32; MAX_SLAB_CLASSES] = {
    let mut table = [0; MAX_SLAB_CLASSES];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      let blocks = (W::BYTES / C::SIZE_CLASSES[cls]) & !1;
      table[cls] = if blocks < 4 {
        4
      } else if blocks > SLOTS {
        SLOTS as u32
      } else {
        blocks as u32
      };
      cls += 1;
    }
    table
  };

  const SIZE: [usize; MAX_SLAB_CLASSES] = {
    let mut table = [0; MAX_SLAB_CLASSES];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      table[cls] = C::SIZE_CLASSES[cls];
      cls += 1;
    }
    table
  };
}

#[inline(always)]
fn class_of<C: Config, W: Way>(layout: Layout) -> Option<usize> {
  if layout.size().wrapping_sub(1) < LARGEST && layout.align() <= MIN_GUARANTEED_ALIGN {
    let table = &Tables::<C, W>::CLASS;
    let cls = table[(layout.size() + 7) >> 3];
    return (cls != LUT_NONE).then_some(cls as usize);
  }
  aligned_class_of::<C>(layout)
}

#[cold]
#[inline(never)]
fn aligned_class_of<C: Config>(layout: Layout) -> Option<usize> {
  ClassTable::<C>::class_for(layout.size(), layout.align())
}

/// How many blocks lie in a drawer, and how many it can take.
#[derive(Clone, Copy)]
struct Fill {
  len: u32,
  cap: u32,
}

#[repr(C, align(128))]
pub struct Drawers {
  // What a free has to know of the arena lies here too, so that it reads nothing else.
  first_granule: usize,
  granules: usize,
  class_map: *const core::sync::atomic::AtomicU8,
  zero_on_free: bool,
  fill: [Fill; MAX_SLAB_CLASSES],
  slots: [[MaybeUninit<NonNull<u8>>; SLOTS]; MAX_SLAB_CLASSES],
}

impl Drawers {
  fn new<C: Config, W: Way>(cell: &SyncCell<'static, C>) -> Self {
    Self {
      first_granule: cell.region_root_addr + cell.metadata_bytes,
      granules: cell.class_map.len(),
      class_map: cell.class_map.as_ptr(),
      zero_on_free: cell.zero_on_free,
      fill: Tables::<C, W>::CAP.map(|cap| Fill { len: 0, cap }),
      slots: [[MaybeUninit::uninit(); SLOTS]; MAX_SLAB_CLASSES],
    }
  }

  /// The class of a live slot. The byte was written before the slot was handed out.
  #[inline(always)]
  fn class_in_map<C: Config>(&self, block: NonNull<u8>) -> Option<usize> {
    let granule = block.addr().get().wrapping_sub(self.first_granule) >> C::GRANULE_SHIFT;
    if granule >= self.granules {
      return None;
    }
    // SAFETY: The map has a byte for each granule, and lives as long as the arena.
    let cls = unsafe { &*self.class_map.add(granule) }.load(Ordering::Relaxed);
    (cls != LUT_NONE).then_some(cls as usize)
  }

  /// Takes a block out of a drawer.
  #[inline(always)]
  fn take<C: Config, W: Way>(
    &mut self,
    cell: &SyncCell<'static, C>,
    layout: Layout,
    shard: impl FnOnce() -> (u16, u32),
  ) -> Result<NonNull<[u8]>, AllocError> {
    let Some(cls) = class_of::<C, W>(layout) else {
      return cell.allocate_impl::<false>(layout, false);
    };
    // SAFETY: Every class in the tables is below 64, and `len` says how many blocks lie in a drawer.
    unsafe {
      let len = self.fill.get_unchecked(cls).len;
      if len == 0 {
        return self.refill::<C, W>(cell, cls, shard());
      }
      let len = len - 1;
      self.fill.get_unchecked_mut(cls).len = len;
      let block = self
        .slots
        .get_unchecked(cls)
        .get_unchecked(len as usize)
        .assume_init();
      let sizes = &Tables::<C, W>::SIZE;
      Ok(NonNull::slice_from_raw_parts(
        block,
        *sizes.get_unchecked(cls),
      ))
    }
  }

  /// # Safety
  /// `block` is live with this layout, and the caller gives it up.
  #[inline(always)]
  unsafe fn put<C: Config, W: Way>(
    &mut self,
    cell: &SyncCell<'static, C>,
    block: NonNull<u8>,
    layout: Layout,
    shard: impl FnOnce() -> (u16, u32),
  ) {
    let cls = if W::BY_MAP {
      self.class_in_map::<C>(block)
    } else {
      class_of::<C, W>(layout)
    };
    let Some(cls) = cls else {
      return unsafe { cell.deallocate_impl(block, layout) };
    };
    if self.zero_on_free {
      unsafe { scrub(block, layout.size()) };
    }
    // SAFETY: As in `take`.
    unsafe {
      let Fill { mut len, cap } = *self.fill.get_unchecked(cls);
      if len == cap {
        len = cap / 2;
        self.flush::<C, W>(cell, cls, len as usize, shard());
      }
      self
        .slots
        .get_unchecked_mut(cls)
        .get_unchecked_mut(len as usize)
        .write(block);
      self.fill.get_unchecked_mut(cls).len = len + 1;
    }
  }

  /// Fills half of an empty drawer from the shard, and takes one block out.
  #[cold]
  #[inline(never)]
  fn refill<C: Config, W: Way>(
    &mut self,
    cell: &SyncCell<'static, C>,
    cls: usize,
    (idx, pagemap_gen): (u16, u32),
  ) -> Result<NonNull<[u8]>, AllocError> {
    let size = Tables::<C, W>::SIZE[cls];
    let layout = Layout::from_size_align(size, MIN_GUARANTEED_ALIGN).map_err(|_| AllocError)?;
    let want = Tables::<C, W>::CAP[cls] as usize / 2;
    let slot = cell.shards.as_slice().get(idx as usize).ok_or(AllocError)?;
    let out = &mut self.slots[cls][..want];
    let mut fill = |inner: &mut InnerOf<C>| {
      cell.drain_remote(slot, inner, cell.remote_drain_batch as usize);
      let mut n = inner.engine.slab.take_many(W::RUNS, cls, out);
      if n == 0 {
        cell.drain_remote(slot, inner, usize::MAX);
        n = inner.engine.slab.take_many(W::RUNS, cls, out);
      }
      if n == 0
        && let Ok(block) =
          inner
            .engine
            .slab
            .allocate_fresh(&cell.pool.0, pagemap_gen, idx, layout, false)
      {
        out[0].write(block.cast());
        n = 1 + inner.engine.slab.take_many(W::RUNS, cls, &mut out[1..]);
      }
      // The drawer hands out its last block first, so the lowest addresses come first.
      out[..n].reverse();
      n
    };
    let n = if W::HELD {
      // SAFETY: The handle holds the lock.
      fill(unsafe { &mut *slot.lock.data_ptr() })
    } else {
      slot.lock.with(fill)
    };
    if n == 0 {
      // Nobody is refused because of what lies in the own drawers.
      self.flush_all::<C, W>(cell, (idx, pagemap_gen));
      return if W::HELD {
        Err(AllocError)
      } else {
        cell.allocate_impl::<false>(layout, false)
      };
    }
    self.fill[cls].len = n as u32 - 1;
    let block = unsafe { self.slots[cls][n - 1].assume_init() };
    Ok(NonNull::slice_from_raw_parts(block, size))
  }

  /// Gives the blocks that have been in a drawer longest back to their shards, until `keep` are left.
  #[cold]
  #[inline(never)]
  fn flush<C: Config, W: Way>(
    &mut self,
    cell: &SyncCell<'static, C>,
    cls: usize,
    keep: usize,
    (idx, pagemap_gen): (u16, u32),
  ) {
    let len = self.fill[cls].len as usize;
    let blocks = &mut self.slots[cls];
    let go = len - keep;
    let root = cell.region_root_addr;
    // The own ones all at once. The others move to the front.
    let mut others = 0;
    let mut own = |inner: &mut InnerOf<C>| {
      if W::RUNS {
        let first = self.first_granule;
        let granule_of = |block: MaybeUninit<NonNull<u8>>| {
          unsafe { block.assume_init() }
            .addr()
            .get()
            .wrapping_sub(first)
            >> C::GRANULE_SHIFT
        };
        let mut i = 0;
        while i < go {
          let granule = granule_of(blocks[i]);
          let mut end = i + 1;
          while end < go && granule_of(blocks[end]) == granule {
            end += 1;
          }
          let off = unsafe { blocks[i].assume_init() }
            .addr()
            .get()
            .wrapping_sub(root);
          let entry = cell
            .load_pagemap_for_off(off)
            .and_then(|(g, entry)| entry.decode(g));
          match entry {
            Some(SyncPageOwner::SmallSlab {
              pagemap_gen: its_gen,
              owner_shard,
              desc_id,
            }) if owner_shard == idx && its_gen == pagemap_gen => {
              unsafe {
                inner.engine.slab.free_run(
                  &cell.pool.0,
                  &cell.slab_empty_page_cache_limit,
                  desc_id,
                  &blocks[i..end],
                )
              };
            }
            _ => {
              blocks.copy_within(i..end, others);
              others += end - i;
            }
          }
          i = end;
        }
        return;
      }
      for i in 0..go {
        let block = unsafe { blocks[i].assume_init() };
        let addr = block.addr().get();
        let entry = cell
          .load_pagemap_for_off(addr.wrapping_sub(root))
          .and_then(|(g, entry)| entry.decode(g));
        match entry {
          Some(SyncPageOwner::SmallSlab {
            pagemap_gen: its_gen,
            owner_shard,
            desc_id,
          }) if owner_shard == idx && its_gen == pagemap_gen => {
            unsafe {
              inner.engine.slab.deallocate(
                &cell.pool.0,
                &cell.slab_empty_page_cache_limit,
                desc_id,
                addr,
              )
            };
          }
          _ => {
            blocks[others].write(block);
            others += 1;
          }
        }
      }
    };
    if let Some(slot) = cell.shards.as_slice().get(idx as usize) {
      if W::HELD {
        // SAFETY: The handle holds the lock.
        own(unsafe { &mut *slot.lock.data_ptr() });
      } else {
        slot.lock.with(own);
      }
    }
    // One exchange for all blocks of the same shard.
    while others != 0 {
      let last = unsafe { blocks[others - 1].assume_init() };
      let last_off = last.addr().get().wrapping_sub(root);
      let Some(owner) = cell.shard_of(last_off) else {
        others -= 1;
        let size = Tables::<C, W>::SIZE[cls];
        let layout = unsafe { Layout::from_size_align_unchecked(size, MIN_GUARANTEED_ALIGN) };
        unsafe { cell.deallocate_impl(last, layout) };
        continue;
      };
      let mut first_off = REMOTE_NONE;
      let mut i = others;
      while i != 0 {
        i -= 1;
        let off = unsafe { blocks[i].assume_init() }
          .addr()
          .get()
          .wrapping_sub(root);
        if cell.shard_of(off) == Some(owner) {
          if first_off != REMOTE_NONE {
            unsafe { RemoteLink::of(cell.usable_base, off).write(RemoteLink::new(first_off)) };
          }
          first_off = off;
          others -= 1;
          blocks[i] = blocks[others];
        }
      }
      if let Some(slot) = cell.shards.as_slice().get(owner as usize) {
        unsafe { push_remote_chain(slot, cell.usable_base, first_off, last_off) };
      }
    }
    blocks.copy_within(go..len, 0);
    self.fill[cls].len = keep as u32;
  }

  /// The bytes of the blocks that lie in the drawers, and the most that can.
  fn held<C: Config>(&self) -> (usize, usize) {
    let bytes = |blocks: fn(&Fill) -> u32| {
      C::SIZE_CLASSES
        .iter()
        .zip(&self.fill)
        .map(|(size, fill)| size * blocks(fill) as usize)
        .sum()
    };
    (bytes(|fill| fill.len), bytes(|fill| fill.cap))
  }

  fn flush_all<C: Config, W: Way>(&mut self, cell: &SyncCell<'static, C>, shard: (u16, u32)) {
    for cls in 0..C::SIZE_CLASSES.len() {
      if self.fill[cls].len != 0 {
        self.flush::<C, W>(cell, cls, 0, shard);
      }
    }
  }
}

/// Pushes blocks that are linked to each other already, from `first` to `last`.
#[inline]
unsafe fn push_remote_chain<S, M>(
  slot: &ShardSlot<S, M>,
  root: NonNull<u8>,
  first: usize,
  last: usize,
) {
  let link = unsafe { RemoteLink::of(root, last) };
  let mut head = slot.freed.0.load(Ordering::Relaxed);
  loop {
    unsafe { link.write(RemoteLink::new(head)) };
    match slot
      .freed
      .0
      .compare_exchange_weak(head, first, Ordering::AcqRel, Ordering::Relaxed)
    {
      Ok(_) => return,
      Err(now) => head = now,
    }
    core::hint::spin_loop();
  }
}

impl<C: Config> SyncCell<'static, C> {
  /// The class of a live slot. The byte was written before the slot was handed out.
  #[inline(always)]
  fn class_in_map(&self, block: NonNull<u8>) -> Option<usize> {
    let first = self.region_root_addr + self.metadata_bytes;
    let granule = block.addr().get().wrapping_sub(first) >> C::GRANULE_SHIFT;
    let cls = self.class_map.get(granule)?.load(Ordering::Relaxed);
    (cls != LUT_NONE).then_some(cls as usize)
  }

  /// The shard that a slot or a TLSF block belongs to.
  #[inline(always)]
  fn shard_of(&self, off: usize) -> Option<u16> {
    let (g, entry) = self.load_pagemap_for_off(off)?;
    match entry.decode(g)? {
      SyncPageOwner::SmallSlab { owner_shard, .. }
      | SyncPageOwner::TlsfSpan { owner_shard, .. } => Some(owner_shard),
      _ => None,
    }
  }
}

/// A shard that one thread has taken before its work begins.
pub struct ThreadHandle<'h, C: Config, W: Way> {
  cell: &'h SyncCell<'static, C>,
  slot: &'h SlotOf<C>,
  shard: (u16, u32),
  wrap_epoch: u64,
  drawers: UnsafeCell<Drawers>,
  _way: PhantomData<(W, *mut ())>,
}

impl<'h, C: Config, W: Way> ThreadHandle<'h, C, W> {
  /// `None` if every shard has a thread.
  pub fn new(arena: &'h SyncArena<'static, C>) -> Option<Self> {
    let cell = &arena.cell;
    for idx in 0..cell.max_shards {
      let state = cell.presence.state(idx)?;
      let word = state.load(Ordering::Acquire);
      if unpack_presence_state(word) != SHARD_STATE_FREE {
        continue;
      }
      let pagemap_gen = unpack_presence_gen(word);
      let wrap_epoch = unpack_presence_wrap_epoch(word);
      let active = pack_presence_word(SHARD_STATE_ACTIVE, pagemap_gen, wrap_epoch);
      if state
        .compare_exchange(word, active, Ordering::AcqRel, Ordering::Acquire)
        .is_err()
      {
        continue;
      }
      let slot = cell.shards.as_slice().get(idx as usize)?;
      if W::HELD {
        // SAFETY: `drop` unlocks it, on this same thread.
        unsafe { slot.lock.raw_lock() };
      }
      return Some(Self {
        cell,
        slot,
        shard: (idx, pagemap_gen),
        wrap_epoch,
        drawers: UnsafeCell::new(Drawers::new::<C, W>(cell)),
        _way: PhantomData,
      });
    }
    None
  }

  /// The bytes of the blocks that lie in the drawers, and the most that can.
  pub fn held(&self) -> (usize, usize) {
    // SAFETY: The handle stays on one thread, and nobody else has a reference.
    unsafe { &*self.drawers.get() }.held::<C>()
  }

  #[inline(always)]
  pub fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    if W::BYTES != 0 {
      // SAFETY: The handle stays on one thread, and nothing in `take` calls back.
      return unsafe { &mut *self.drawers.get() }.take::<C, W>(self.cell, layout, || self.shard);
    }
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    // SAFETY: The handle holds the lock, and stays on one thread.
    let inner = unsafe { &mut *self.slot.lock.data_ptr() };
    self
      .cell
      .allocate_in_shard::<false>(self.slot, inner, self.shard, layout, false)
      .map_err(|_| AllocError)
  }

  /// # Safety
  /// As for `Allocator::deallocate`.
  #[inline(always)]
  pub unsafe fn deallocate(&self, block: NonNull<u8>, layout: Layout) {
    if W::BYTES != 0 {
      // SAFETY: As above, and the caller gives the block up.
      let drawers = unsafe { &mut *self.drawers.get() };
      return unsafe { drawers.put::<C, W>(self.cell, block, layout, || self.shard) };
    }
    if layout.size() == 0 {
      return;
    }
    let addr = block.addr().get();
    let off = addr.wrapping_sub(self.cell.region_root_addr);
    let owner = self
      .cell
      .load_pagemap_for_off(off)
      .and_then(|(g, entry)| entry.decode(g));
    // SAFETY: The handle holds the lock, and stays on one thread.
    let inner = unsafe { &mut *self.slot.lock.data_ptr() };
    match owner {
      Some(SyncPageOwner::SmallSlab {
        pagemap_gen,
        owner_shard,
        desc_id,
      }) => {
        if (owner_shard, pagemap_gen) == self.shard {
          unsafe {
            inner.engine.slab.deallocate(
              &self.cell.pool.0,
              &self.cell.slab_empty_page_cache_limit,
              desc_id,
              addr,
            )
          };
        } else if let Some(slot) = self.cell.shards.as_slice().get(owner_shard as usize) {
          unsafe { push_remote(slot, self.cell.usable_base, off) };
        }
      }
      Some(SyncPageOwner::TlsfSpan {
        pagemap_gen,
        owner_shard,
        desc_id,
      }) if (owner_shard, pagemap_gen) == self.shard => {
        unsafe {
          inner.engine.spans.deallocate(
            &self.cell.pool.0,
            &self.cell.tlsf_empty_span_cache_limit,
            desc_id,
            addr,
          )
        };
      }
      _ => unsafe { self.cell.deallocate_impl(block, layout) },
    }
  }
}

impl<C: Config, W: Way> Drop for ThreadHandle<'_, C, W> {
  fn drop(&mut self) {
    self
      .drawers
      .get_mut()
      .flush_all::<C, W>(self.cell, self.shard);
    if W::HELD {
      // SAFETY: `new` has locked it, and no reference to the shard is left.
      unsafe { self.slot.lock.raw_unlock() };
    }
    let (idx, pagemap_gen) = self.shard;
    if let Some(state) = self.cell.presence.state(idx) {
      let next = pack_presence_word(SHARD_STATE_ABANDONED, pagemap_gen, self.wrap_epoch);
      state.store(next, Ordering::Release);
    }
    self
      .cell
      .presence
      .header()
      .given_up
      .fetch_add(1, Ordering::Release);
  }
}

std::thread_local! {
  /// The drawers for the arena that this thread used last.
  static NEAREST: Cell<(u64, *mut Drawers)> = const { Cell::new((0, core::ptr::null_mut())) };
  static ALL: UnsafeCell<Vec<(u64, *mut Drawers)>> = const { UnsafeCell::new(Vec::new()) };
}

/// The same drawers behind thread-local storage, so that any thread can use the same value.
pub struct Threaded<'h, C: Config, W: Way> {
  cell: &'h SyncCell<'static, C>,
  _way: PhantomData<fn() -> W>,
}

impl<'h, C: Config, W: Way> Threaded<'h, C, W> {
  pub fn new(arena: &'h SyncArena<'static, C>) -> Self {
    const { assert!(!W::HELD && W::BYTES != 0) };
    Self {
      cell: &arena.cell,
      _way: PhantomData,
    }
  }

  #[inline(always)]
  fn drawers(&self) -> &mut Drawers {
    let (id, at) = NEAREST.with(Cell::get);
    // SAFETY: The drawers belong to this thread, and stay until it calls `leave`.
    unsafe {
      if id == self.cell.arena_id {
        &mut *at
      } else {
        &mut *self.open()
      }
    }
  }

  #[cold]
  #[inline(never)]
  fn open(&self) -> *mut Drawers {
    let id = self.cell.arena_id;
    ALL.with(|all| {
      // SAFETY: Only this thread has the list, and nothing here calls back.
      let all = unsafe { &mut *all.get() };
      let at = match all.iter().find(|(its, _)| *its == id) {
        Some(&(_, at)) => at,
        None => {
          let at = Box::into_raw(Box::new(Drawers::new::<C, W>(self.cell)));
          all.push((id, at));
          at
        }
      };
      NEAREST.with(|nearest| nearest.set((id, at)));
      at
    })
  }

  #[inline(always)]
  pub fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    self
      .drawers()
      .take::<C, W>(self.cell, layout, || self.cell.bind_shard())
  }

  /// # Safety
  /// As for `Allocator::deallocate`.
  #[inline(always)]
  pub unsafe fn deallocate(&self, block: NonNull<u8>, layout: Layout) {
    // SAFETY: Forwarded.
    unsafe {
      self
        .drawers()
        .put::<C, W>(self.cell, block, layout, || self.cell.bind_shard())
    }
  }

  /// # Safety
  /// As for `Allocator::grow_zeroed`.
  #[inline]
  pub unsafe fn grow_zeroed(
    &self,
    block: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let slot = self.slot_len(block);
    if new.size() <= slot && block.addr().get() & (new.align() - 1) == 0 {
      // SAFETY: The caller owns the whole slot.
      unsafe {
        block
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, slot - old.size());
      }
      return Ok(NonNull::slice_from_raw_parts(block, slot));
    }
    let next = self.allocate(new)?;
    // SAFETY: Both blocks are live and have the bytes of the old one.
    unsafe {
      let to = next.cast::<u8>();
      to.copy_from_nonoverlapping(block, old.size());
      to.byte_add(old.size())
        .as_ptr()
        .write_bytes(0, next.len() - old.size());
      self.deallocate(block, old);
    }
    Ok(next)
  }

  /// # Safety
  /// As for `Allocator::shrink`.
  #[inline]
  pub unsafe fn shrink(
    &self,
    block: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let slot = self.slot_len(block);
    if new.size() <= slot && block.addr().get() & (new.align() - 1) == 0 {
      return Ok(NonNull::slice_from_raw_parts(block, slot));
    }
    let next = self.allocate(new)?;
    // SAFETY: Both blocks are live and have the bytes of the new one.
    unsafe {
      next
        .cast::<u8>()
        .copy_from_nonoverlapping(block, new.size());
      self.deallocate(block, old);
    }
    Ok(next)
  }

  /// 0 if the block is no slot.
  #[inline(always)]
  fn slot_len(&self, block: NonNull<u8>) -> usize {
    let sizes = &Tables::<C, W>::SIZE;
    self
      .cell
      .class_in_map(block)
      .and_then(|cls| sizes.get(cls).copied())
      .unwrap_or(0)
  }

  /// What a thread would do when it ends.
  pub fn leave(&self) {
    let id = self.cell.arena_id;
    let at = self.open();
    // SAFETY: `open` has just returned the drawers of this thread, and they leave the list here.
    let mut drawers = unsafe { Box::from_raw(at) };
    drawers.flush_all::<C, W>(self.cell, self.cell.bind_shard());
    ALL.with(|all| unsafe { &mut *all.get() }.retain(|(its, _)| *its != id));
    NEAREST.with(|nearest| nearest.set((0, core::ptr::null_mut())));
  }
}
