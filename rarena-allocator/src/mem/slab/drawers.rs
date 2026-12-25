//! The blocks that were freed last, at hand for the next allocations of their size classes.
//!
//! Each class has a drawer: a row of pointers in the region. A free puts its block into the drawer of its
//! class, the next allocation of the class takes the last one out, and neither looks at a page. For its page,
//! a block at hand is a used slot. So a page with such a block stays, and stays in the map.

use core::{alloc::Layout, marker::PhantomData, ptr::NonNull};

use super::super::{
  config::{ClassTable, Config, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN},
  granule::{DrawerLayout, GranulePool},
};

/// The number of a drawer. It is that of its size class and one, or 0 for what has no class.
///
/// So the map of a fresh region, which is zero, names no class anywhere.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub(super) struct Drawer(u8);

/// The numbers of all drawers. Nothing makes a [`Drawer`] beyond them.
const DRAWERS: usize = MAX_SLAB_CLASSES + 1;

impl Drawer {
  /// The one for what has no class. It never has room for a block.
  pub(super) const NONE: Self = Self(0);

  #[inline(always)]
  pub(super) const fn of(cls: usize) -> Self {
    if cls < MAX_SLAB_CLASSES {
      Self(cls as u8 + 1)
    } else {
      Self::NONE
    }
  }

  #[inline(always)]
  pub(super) const fn class(self) -> Option<usize> {
    (self.0 as usize).checked_sub(1)
  }
}

/// The largest size that finds its drawer in `Drawers::BY_SIZE`.
const LARGEST: usize = 8192;

/// How far the sizes in `Drawers::BY_SIZE` are apart: by the alignment that every slot has.
const STEP: usize = MIN_GUARANTEED_ALIGN;

/// A place in a drawer.
type Place = NonNull<NonNull<u8>>;

/// The drawers of an engine, and the map that knows the class of a block by its address.
pub(super) struct Drawers<C> {
  /// The first byte behind the tables of the region.
  data: NonNull<u8>,
  granules: usize,
  /// The drawer for the blocks in each granule.
  map: NonNull<Drawer>,
  /// The place for the next block of each class.
  ///
  /// It does not lie beside the limit: together, the two would be read at once, and a processor cannot forward
  /// the store of one half to that.
  tops: [Place; DRAWERS],
  /// The place where a drawer is full. For a closed one, that is where it begins.
  limits: [Place; DRAWERS],
  /// Where each drawer begins, and the one before it ends.
  bottoms: [Place; DRAWERS + 1],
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
    while cls < C::SIZE_CLASSES.len() {
      table[cls + 1] = C::SIZE_CLASSES[cls];
      cls += 1;
    }
    table
  };

  /// How many blocks the drawer of a class takes if none takes more than `most`. It is no more than half of a
  /// page, so no class has more than half of a granule at hand.
  fn length(cls: usize, most: u32) -> usize {
    let table = &ClassTable::<C>::CLASS_GEOM;
    let half = table.get(cls).map_or(0, |geom| geom.slot_cap / 2);
    half.min(most) as usize
  }

  /// How many places all drawers have if none takes more than `most` blocks.
  pub(super) fn places(most: u32) -> usize {
    (0..C::SIZE_CLASSES.len())
      .map(|cls| Self::length(cls, most))
      .sum()
  }

  /// Empty drawers, all of them closed, and a map without a page.
  ///
  /// # Safety
  /// `pool` is fresh, `layout` is its own, and only these drawers use what it names.
  pub(super) unsafe fn new(pool: &GranulePool<C>, layout: DrawerLayout) -> Self {
    // SAFETY: The layout has put the map and the places in front of the data.
    let (data, map, first) = unsafe {
      (
        pool.ptr_at(pool.metadata_bytes()),
        pool.ptr_at(layout.map_off).cast(),
        pool.ptr_at(layout.places_off).cast::<NonNull<u8>>(),
      )
    };
    // The drawer of the first class begins where `NONE` does, which has no place.
    let mut bottoms = [first; DRAWERS + 1];
    let mut end = first;
    for (cls, bottom) in bottoms.iter_mut().skip(2).enumerate() {
      // SAFETY: The layout has room for as many places as all lengths together.
      end = unsafe { end.add(Self::length(cls, layout.most)) };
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

  /// The size of the slots in a drawer.
  #[inline(always)]
  pub(super) fn slot_size(drawer: Drawer) -> usize {
    let table = &Self::SLOT_SIZES;
    // SAFETY: No drawer has a number beyond the table.
    unsafe { *table.get_unchecked(drawer.0 as usize) }
  }

  /// The granule of an address, and how far behind the start of the data it is. Outside of the data, no
  /// granule of the map is that one.
  #[inline(always)]
  pub(super) fn locate(&self, addr: usize) -> (usize, usize) {
    let off = addr.wrapping_sub(self.data.addr().get());
    (off >> C::GRANULE_SHIFT, off)
  }

  /// The drawer for the blocks in a granule.
  #[inline(always)]
  pub(super) fn of_granule(&self, granule: usize) -> Drawer {
    if granule >= self.granules {
      return Drawer::NONE;
    }
    // SAFETY: The map has a byte for each granule. It was zero, and only `set` writes to it.
    unsafe { self.map.add(granule).read() }
  }

  /// Says that a granule is a page of the class of `drawer`, or no page any more.
  pub(super) fn set(&mut self, granule: u32, drawer: Drawer) {
    if (granule as usize) < self.granules {
      // SAFETY: As above.
      unsafe { self.map.add(granule as usize).write(drawer) };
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
    let at = drawer.0 as usize;
    // SAFETY: No drawer has a number beyond the arrays. Between the bottom and the top of one, each place has
    // a block.
    unsafe {
      let top = self.tops.get_unchecked_mut(at);
      if *top == *self.bottoms.get_unchecked(at) {
        return None;
      }
      *top = top.sub(1);
      Some(top.read())
    }
  }

  /// Puts the block at `off` into a drawer, and returns it. `None` if the drawer is full or closed.
  ///
  /// # Safety
  /// `drawer` is that of the granule of `off`.
  #[inline(always)]
  pub(super) unsafe fn put(&mut self, drawer: Drawer, off: usize) -> Option<NonNull<u8>> {
    let at = drawer.0 as usize;
    // SAFETY: No drawer has a number beyond the arrays. Below its limit, a drawer has a place. That for
    // everything without a class has none, so `off` is inside of the data.
    unsafe {
      let top = *self.tops.get_unchecked(at);
      if top == *self.limits.get_unchecked(at) {
        return None;
      }
      let block = self.block(off);
      top.write(block);
      *self.tops.get_unchecked_mut(at) = top.add(1);
      Some(block)
    }
  }

  /// Lets a drawer take blocks again.
  #[inline(always)]
  pub(super) fn open(&mut self, drawer: Drawer) {
    let at = drawer.0 as usize;
    // SAFETY: No drawer has a number beyond the arrays, and `bottoms` is longer by one.
    unsafe { *self.limits.get_unchecked_mut(at) = *self.bottoms.get_unchecked(at + 1) };
  }

  /// Lets an empty drawer take no block until it is opened.
  pub(super) fn close(&mut self, drawer: Drawer) {
    let at = drawer.0 as usize;
    if let (Some(limit), Some(bottom)) = (self.limits.get_mut(at), self.bottoms.get(at)) {
      *limit = *bottom;
    }
  }

  /// How many blocks lie in a drawer.
  #[inline(always)]
  pub(super) fn len(&self, drawer: Drawer) -> usize {
    let at = drawer.0 as usize;
    // SAFETY: No drawer has a number beyond the arrays, and its top is never below its bottom.
    unsafe {
      let top = *self.tops.get_unchecked(at);
      top.offset_from_unsigned(*self.bottoms.get_unchecked(at))
    }
  }

  /// All drawers that can have a block.
  pub(super) fn all() -> impl Iterator<Item = Drawer> {
    (0..C::SIZE_CLASSES.len()).map(Drawer::of)
  }

  /// How many blocks lie in all drawers, and the bytes of their slots.
  pub(super) fn contents(&self) -> (usize, usize) {
    Self::all().fold((0, 0), |(blocks, bytes), drawer| {
      let len = self.len(drawer);
      (blocks + len, bytes + len * Self::slot_size(drawer))
    })
  }

  pub(super) fn is_empty(&self) -> bool {
    Self::all().all(|drawer| self.len(drawer) == 0)
  }
}

#[cfg(test)]
impl<C: Config> Drawers<C> {
  /// The blocks in a drawer, the first one first.
  pub(super) fn blocks(&self, drawer: Drawer) -> Vec<NonNull<u8>> {
    let bottom = self.bottoms[drawer.0 as usize];
    // SAFETY: Each place below the top has a block.
    (0..self.len(drawer))
      .map(|at| unsafe { bottom.add(at).read() })
      .collect()
  }

  pub(super) fn verify(&self) {
    assert_eq!(self.tops[0], self.limits[0]);
    for at in 0..DRAWERS {
      let [bottom, end] = [self.bottoms[at], self.bottoms[at + 1]];
      assert!((bottom..=end).contains(&self.tops[at]));
      assert!(self.limits[at] == end || (self.limits[at], self.tops[at]) == (bottom, bottom));
    }
  }
}

#[cfg(test)]
mod tests;
