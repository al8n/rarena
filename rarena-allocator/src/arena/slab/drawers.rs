//! The blocks that were freed last, at hand for the next allocations of their size classes.
//!
//! Each class has a drawer: a row of pointers in the region. A free puts its block into the drawer of its
//! class, the next allocation of the class takes the last one out, and neither looks at a page. For its page,
//! a block at hand is a used slot. So the page stays, and stays in the map.

use core::{alloc::Layout, hint::assert_unchecked, marker::PhantomData, ptr::NonNull};

use super::{
  super::{
    config::{ClassTable, Config, MIN_GUARANTEED_ALIGN},
    granule::{DrawerLayout, GranulePool},
  },
  SlabMeta,
};

/// The number of a drawer: that of its size class and one.
///
/// It has six bits, because so many are free in the address of a descriptor. 0 is the drawer that never has
/// room, for blocks without a class. The last one of 64 classes gets it too, and goes without a drawer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub(super) struct Drawer(u8);

/// The numbers of all drawers.
const DRAWERS: usize = 1 << 6;

const _: () = assert!(align_of::<SlabMeta>() >= DRAWERS);

impl Drawer {
  const NONE: Self = Self(0);

  #[inline(always)]
  pub(super) const fn of(cls: usize) -> Self {
    Self(((cls + 1) % DRAWERS) as u8)
  }

  #[inline(always)]
  pub(super) const fn index(self) -> usize {
    // SAFETY: `of`, `PageRef::drawer` and `Drawers::opened` are the only ways to a number, and all of them keep
    // it below `DRAWERS`. With that, no index of a drawer needs a check.
    unsafe { assert_unchecked((self.0 as usize) < DRAWERS) };
    self.0 as usize
  }
}

/// What the map says of a granule: the address of the descriptor if it is a slab page, with the number of its
/// drawer in the low bits. Otherwise it is null, as in a region that has just been zeroed.
#[derive(Clone, Copy)]
pub(super) struct PageRef(*mut u8);

impl PageRef {
  pub(super) const NONE: Self = Self(core::ptr::null_mut());

  pub(super) fn new(meta: NonNull<u8>, drawer: Drawer) -> Self {
    Self(meta.as_ptr().map_addr(|addr| addr | drawer.index()))
  }

  #[inline(always)]
  pub(super) fn drawer(self) -> Drawer {
    Drawer((self.0.addr() % DRAWERS) as u8)
  }

  /// The descriptor. `None` if the granule is no slab page.
  #[inline(always)]
  pub(super) fn meta(self) -> Option<NonNull<u8>> {
    NonNull::new(self.0.map_addr(|addr| addr & !(DRAWERS - 1)))
  }
}

/// The largest size that finds its drawer in `Drawers::BY_SIZE`.
const LARGEST: usize = 8192;

/// How far the sizes in `Drawers::BY_SIZE` are apart: by the alignment that every slot has.
const STEP: usize = MIN_GUARANTEED_ALIGN;

/// How many allocations find their drawer closed after a shortage, and leave it so. One without a drawer
/// counts as well.
///
/// Before an arena refuses a block, it empties the drawers. One that stays full refuses again and again, and
/// that would cost it more than the drawers save.
const REST: u32 = 64;

/// A place in a drawer. It has a block if it lies below the top.
type Place = NonNull<*mut u8>;

/// The drawers of an engine, and the map that knows the page of a block by its address.
pub(super) struct Drawers<C> {
  /// The first byte behind the tables of the region.
  data: NonNull<u8>,
  granules: usize,
  /// A [`PageRef`] for each granule.
  map: NonNull<*mut u8>,
  /// The place for the next block of each drawer.
  tops: [Place; DRAWERS],
  /// The place where a drawer is full. For a closed one, that is where it begins.
  limits: [Place; DRAWERS],
  /// Where each drawer begins, and the one before it ends.
  bottoms: [Place; DRAWERS + 1],
  /// How many blocks each drawer takes.
  capacities: [u32; DRAWERS],
  /// A bit for each drawer that is open. The others have no block.
  opened: u64,
  /// How many more times a closed drawer stays closed.
  rest: u32,
  _config: PhantomData<C>,
}

impl<C: Config> Drawers<C> {
  const BY_SIZE: [Drawer; LARGEST / STEP + 1] = {
    let mut table = [Drawer::NONE; LARGEST / STEP + 1];
    let mut cls = 0;
    let mut at = 1;
    while at < table.len() {
      while cls < C::SIZE_CLASSES.len() && C::SIZE_CLASSES[cls] < at * STEP {
        cls += 1;
      }
      if cls < C::SIZE_CLASSES.len() {
        table[at] = Drawer::of(cls);
      }
      at += 1;
    }
    table
  };

  const SLOT_SIZES: [usize; DRAWERS] = {
    let mut table = [0; DRAWERS];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() && cls + 1 < DRAWERS {
      table[cls + 1] = C::SIZE_CLASSES[cls];
      cls += 1;
    }
    table
  };

  /// How many blocks each drawer takes if none takes more than `most`. Smaller classes can hold
  /// up to `min(256, 16 KiB / size)` blocks and larger ones up to 64, never more than half of a
  /// page so no class has more than half of a granule at hand.
  fn capacities(most: u32) -> [u32; DRAWERS] {
    let mut capacities = [0; DRAWERS];
    let table = &ClassTable::<C>::CLASS_GEOM;
    for ((capacity, geom), &size) in capacities
      .iter_mut()
      .skip(1)
      .zip(table)
      .zip(C::SIZE_CLASSES)
    {
      let by_size = (16usize << 10)
        .checked_div(size)
        .map_or(0, |n| n.clamp(64, 256) as u32);
      *capacity = most.min(by_size).min(geom.slot_cap / 2);
    }
    capacities
  }

  /// How many places all drawers have if none takes more than `most` blocks.
  pub(super) fn places(most: u32) -> usize {
    Self::capacities(most)
      .iter()
      .map(|&capacity| capacity as usize)
      .sum()
  }

  /// Empty drawers, all of them closed, and a map without a page. When `enabled` is `false`,
  /// every drawer has zero capacity so `put` and `take` always miss without checking a runtime
  /// flag on the hot path.
  ///
  /// # Safety
  /// `pool` is fresh, `layout` is its own, and only these drawers use what it names.
  pub(super) unsafe fn new(pool: &GranulePool<C>, layout: DrawerLayout, enabled: bool) -> Self {
    // SAFETY: The layout has put the map and the places in front of the data.
    let (data, map, first) = unsafe {
      (
        pool.ptr_at(pool.metadata_bytes()),
        pool.ptr_at(layout.map_off).cast(),
        pool.ptr_at(layout.places_off).cast::<*mut u8>(),
      )
    };
    let capacities = if enabled {
      Self::capacities(layout.most)
    } else {
      [0; DRAWERS]
    };
    let mut bottoms = [first; DRAWERS + 1];
    let mut end = first;
    for (bottom, &capacity) in bottoms.iter_mut().skip(1).zip(&capacities) {
      // SAFETY: The layout has room for the places of all drawers.
      end = unsafe { end.add(capacity as usize) };
      *bottom = end;
    }
    let mut tops = [first; DRAWERS];
    for (top, bottom) in tops.iter_mut().zip(&bottoms) {
      *top = *bottom;
    }
    Self {
      data,
      granules: pool.num_data_granules() as usize,
      map,
      tops,
      limits: tops,
      bottoms,
      capacities,
      opened: 0,
      rest: 0,
      _config: PhantomData,
    }
  }

  /// The drawer for a new block. `None` if that takes a search.
  #[inline(always)]
  pub(super) fn for_layout(layout: Layout) -> Option<Drawer> {
    let table = &Self::BY_SIZE;
    if layout.size() > LARGEST || layout.align() > STEP {
      return None;
    }
    table
      .get((layout.size() + (STEP - 1)) >> STEP.trailing_zeros())
      .copied()
  }

  /// The size of the slots in a drawer that has room for some.
  #[inline(always)]
  pub(super) fn slot_size(drawer: Drawer) -> usize {
    let table = &Self::SLOT_SIZES;
    table[drawer.index()]
  }

  /// What the map says of the granule of `addr`, and how far `addr` is behind the start of the data. `None` if
  /// it is not inside of the data.
  #[inline(always)]
  pub(super) fn page_at(&self, addr: usize) -> Option<(PageRef, usize)> {
    // Below the data, this is a large number.
    let off = addr.wrapping_sub(self.data.addr().get());
    let granule = off >> C::GRANULE_SHIFT;
    if granule >= self.granules {
      return None;
    }
    // SAFETY: The map has an entry for each granule.
    let page = unsafe { self.map.add(granule).read() };
    Some((PageRef(page), off))
  }

  /// Says that a granule is this page, or that it is none any more.
  pub(super) fn set_page(&mut self, granule: u32, page: PageRef) {
    if (granule as usize) < self.granules {
      // SAFETY: As above.
      unsafe { self.map.add(granule as usize).write(page.0) };
    }
  }

  /// The block that lies `off` bytes behind the start of the data.
  ///
  /// The pointer is good for the whole slot, unlike the one that a caller gives back.
  ///
  /// # Safety
  /// `off` is inside of the data.
  #[inline(always)]
  pub(super) unsafe fn block(&self, off: usize) -> NonNull<u8> {
    // SAFETY: As the caller promises.
    unsafe { self.data.byte_add(off) }
  }

  /// Takes the block out that came last.
  #[inline(always)]
  pub(super) fn take(&mut self, drawer: Drawer) -> Option<NonNull<u8>> {
    let top = &mut self.tops[drawer.index()];
    if *top == self.bottoms[drawer.index()] {
      return None;
    }
    // SAFETY: Between the bottom and the top of a drawer, each place has a block.
    unsafe {
      *top = top.sub(1);
      Some(NonNull::new_unchecked(top.read()))
    }
  }

  /// Puts the block at `off` into a drawer, and returns it. `None` if the drawer is full or closed.
  ///
  /// # Safety
  /// `off` is inside of the data. A slot of the drawer's class lies there, and its owner has given it up.
  #[inline(always)]
  pub(super) unsafe fn put(&mut self, drawer: Drawer, off: usize) -> Option<NonNull<u8>> {
    let top = &mut self.tops[drawer.index()];
    if *top == self.limits[drawer.index()] {
      return None;
    }
    // SAFETY: Below its limit, a drawer has a place. The caller vouches for `off`.
    unsafe {
      let block = self.data.byte_add(off);
      top.write(block.as_ptr());
      *top = top.add(1);
      Some(block)
    }
  }

  /// Opens a drawer if it is closed, unless all of them rest.
  #[inline(always)]
  pub(super) fn open(&mut self, drawer: Drawer) {
    if self.limits[drawer.index()] != self.bottoms[drawer.index()] {
      return;
    }
    if self.rest != 0 {
      self.rest -= 1;
      return;
    }
    self.limits[drawer.index()] = self.bottoms[drawer.index() + 1];
    self.opened |= 1 << drawer.index();
  }

  /// Lets an empty drawer take no block until it is opened.
  pub(super) fn close(&mut self, drawer: Drawer) {
    self.limits[drawer.index()] = self.bottoms[drawer.index()];
    self.opened &= !(1 << drawer.index());
  }

  /// Keeps closed drawers closed for the next [`REST`] allocations that find them so.
  pub(super) fn rest(&mut self) {
    self.rest = REST;
  }

  /// How many blocks lie in a drawer.
  pub(super) fn len(&self, drawer: Drawer) -> usize {
    let (top, bottom) = (self.tops[drawer.index()], self.bottoms[drawer.index()]);
    // SAFETY: The top of a drawer is never below its bottom.
    unsafe { top.offset_from_unsigned(bottom) }
  }

  /// How many blocks a drawer takes.
  #[inline(always)]
  pub(super) fn capacity(&self, drawer: Drawer) -> u32 {
    self.capacities[drawer.index()]
  }

  /// The drawers that are open now. No other one has a block.
  pub(super) fn opened(&self) -> impl Iterator<Item = Drawer> + use<C> {
    let mut opened = self.opened;
    core::iter::from_fn(move || {
      if opened == 0 {
        return None;
      }
      let at = opened.trailing_zeros();
      opened &= opened - 1;
      Some(Drawer(at as u8))
    })
  }

  /// How many blocks lie in all drawers, and the bytes of their slots.
  pub(super) fn contents(&self) -> (usize, usize) {
    self.opened().fold((0, 0), |(blocks, bytes), drawer| {
      let len = self.len(drawer);
      (blocks + len, bytes + len * Self::slot_size(drawer))
    })
  }

  pub(super) fn is_empty(&self) -> bool {
    self.opened().all(|drawer| self.len(drawer) == 0)
  }
}

#[cfg(test)]
impl<C: Config> Drawers<C> {
  /// The blocks in a drawer, the first one first.
  pub(super) fn blocks(&self, drawer: Drawer) -> Vec<NonNull<u8>> {
    let bottom = self.bottoms[drawer.index()];
    // SAFETY: Each place below the top has a block.
    (0..self.len(drawer))
      .map(|at| NonNull::new(unsafe { bottom.add(at).read() }).unwrap())
      .collect()
  }

  pub(super) fn verify(&self) {
    assert_eq!(self.capacities[0], 0);
    for at in 0..DRAWERS {
      let [bottom, end] = [self.bottoms[at], self.bottoms[at + 1]];
      // SAFETY: Both are places of the same table, in this order.
      assert_eq!(
        unsafe { end.offset_from_unsigned(bottom) },
        self.capacities[at] as usize
      );
      if self.opened >> at & 1 != 0 {
        assert_eq!(self.limits[at], end);
        assert!((bottom..=end).contains(&self.tops[at]));
      } else {
        assert_eq!((self.limits[at], self.tops[at]), (bottom, bottom));
      }
    }
  }
}

#[cfg(test)]
mod tests;
