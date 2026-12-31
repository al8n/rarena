//! What holds for the drawers of all threads and the pages together, and bursts of blocks that check it.

use std::collections::{BTreeMap, BTreeSet};

use super::{
  super::{
    pool::{AtomicPageMapEntry, SyncPageOwner},
    unpack_presence_gen,
  },
  *,
};

impl<C: Config> SyncCell<'_, C> {
  /// Checks the drawers, the pages and the two maps against each other. Returns how many blocks lie at hand.
  pub(in crate::arena::sync) fn verify_invariants(&mut self) -> usize {
    let mut at_hand = BTreeSet::new();
    let mut reserved = 0;
    for slot in self.shards.as_slice() {
      let Some(drawers) = slot.drawers() else {
        continue;
      };
      // SAFETY: `&mut self` is all there is of the arena.
      reserved += unsafe { drawers.with_owner(|owner| drawers.verify::<C>(owner, &mut at_hand)) };
    }
    assert_eq!(self.budget.0.reserved.load(Ordering::Relaxed), reserved);
    assert!(reserved <= self.budget.0.limit);

    // Each slab page has a word in either map, and no other granule has one in the map of the slab pages.
    let Some(map) = self.slab_map else {
      return 0;
    };
    let mut pages = BTreeMap::new();
    let data = self.region_root_addr + self.metadata_bytes;
    for (i, slot) in self.shards.as_slice().iter().enumerate() {
      let state = self.presence.state(i as u16);
      let generation = state.map_or(1, |state| {
        unpack_presence_gen(state.load(Ordering::Relaxed))
      });
      for page in slot
        .lock
        .with(|inner| inner.engine.slab.verify_slab_pages(&at_hand))
      {
        let begins = data + ((page.granule as usize) << C::GRANULE_SHIFT);
        let row = if state.is_some() && !begins.is_power_of_two() {
          drawer(page.class + 1)
        } else {
          0
        };
        let word = page.descriptor.addr().get() | row;
        let owner = AtomicPageMapEntry::small_slab(generation, i as u16, page.id);
        let twice = pages.insert(page.granule, (word, owner.decode(page.granule)));
        assert!(twice.is_none(), "two shards have the same page");
      }
    }
    for granule in 0..self.num_data_granules {
      let off = self.metadata_bytes + ((granule as usize) << C::GRANULE_SHIFT);
      let owner = self.load_pagemap_for_off(off).unwrap().1.decode(granule);
      // SAFETY: The map has a word for each granule.
      let word = unsafe { map.entries.add(granule as usize).as_ref() }.load(Ordering::Relaxed);
      let is_slab = matches!(owner, Some(SyncPageOwner::SmallSlab { .. }));
      match pages.get(&granule) {
        Some(&page) => assert_eq!((word.addr(), owner), page),
        None => assert!(word.is_null() && !is_slab),
      }
    }
    at_hand.len()
  }
}

impl<E: Counts> Drawers<E> {
  /// Whether every place is a zero, as the constructor writes it.
  #[cfg(not(loom))]
  fn places_are_written<C: Config>(&self) -> bool {
    C::SIZE_CLASSES
      .iter()
      .zip(&self.bottoms[1..])
      .all(|(&size, &bottom)| {
        // SAFETY: A drawer has so many places. Nobody else uses them.
        (0..max_slots(size)).all(|at| unsafe { bottom.add(at).cast::<usize>().read() } == 0)
      })
  }

  /// Adds the blocks in these drawers to `at_hand`, and returns the room of all drawers together.
  fn verify<C: Config>(&self, owner: &Owner, at_hand: &mut BTreeSet<usize>) -> usize {
    let mut room = 0;
    for row in 0..CLASSES {
      let size = row
        .checked_sub(1)
        .and_then(|class| C::SIZE_CLASSES.get(class))
        .copied();
      let places = (owner.limits[row].addr() - self.bottoms[row].addr()) / size_of::<Block>();
      assert!(self.len(row) <= places && places <= size.map_or(0, max_slots));
      assert_eq!((owner.open >> row) & 1 == 1, places != 0);
      room += places * size.unwrap_or(0);
      for at in 0..self.len(row) {
        // SAFETY: So many places hold blocks.
        let block = unsafe { self.bottoms[row].add(at).read().assume_init() };
        let addr = block.addr().get();
        // The shard hands out the blocks of every page, but the map names no drawer if a block without bytes can have
        // the address of the page.
        let page = addr >> C::GRANULE_SHIFT << C::GRANULE_SHIFT;
        let named = if page.is_power_of_two() { 0 } else { row };
        assert_eq!(self.map.lookup::<C>(addr), Some((named, block)));
        assert!(at_hand.insert(addr), "a block lies at hand twice");
      }
    }
    assert_eq!(owner.room, room);
    room
  }
}

#[cfg(not(loom))]
mod bursts;
