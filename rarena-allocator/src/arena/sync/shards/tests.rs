//! What holds for the pages of a shard whenever nobody has its lock.

use std::{collections::BTreeSet, vec::Vec};

use super::{super::super::config::BitmapTier, *};

/// A slab page, as the maps of the arena have to know it.
pub struct Page {
  pub granule: u32,
  pub id: u32,
  pub class: usize,
  pub descriptor: NonNull<u8>,
}

fn ones(mut word: u64) -> impl Iterator<Item = usize> {
  core::iter::from_fn(move || {
    let at = word.trailing_zeros() as usize;
    word &= word.checked_sub(1)?;
    Some(at)
  })
}

impl<C: Config> SyncSlabShard<C> {
  /// Checks the lists of the shard and the bits of each page, and returns the pages.
  ///
  /// `at_hand` has the addresses of all blocks that lie in drawers. For their pages, they are used slots.
  pub(in crate::arena::sync) fn verify_invariants(&self, at_hand: &BTreeSet<usize>) -> Vec<Page> {
    let mut pages: Vec<Page> = Vec::new();
    let mut used = 0;
    for class in 0..MAX_SLAB_CLASSES {
      let first = self.partial_head[class];
      // SAFETY: The head of a list is a live descriptor of this shard.
      let first = (first != DESC_NONE).then(|| unsafe { self.meta_ptr(first) });
      assert_eq!(self.partial_meta[class], first);
      let mut empty = 0;
      for (head, state) in [
        (self.partial_head[class], PageListState::Partial),
        (self.full_head[class], PageListState::Full),
        (self.empty_head[class], PageListState::EmptyCached),
      ] {
        let (mut before, mut id) = (DESC_NONE, head);
        while id != DESC_NONE {
          assert!(
            pages.iter().all(|page| page.id != id),
            "a page is in two places"
          );
          // SAFETY: Every link names a live descriptor of this shard as well.
          let descriptor = unsafe { self.meta_ptr(id) };
          // SAFETY: As above, and nobody writes to it meanwhile.
          let meta = unsafe { descriptor.cast::<SlabMeta>().as_ref() };
          assert_eq!((meta.prev, meta.list_state), (before, state));
          assert_eq!(meta.class_idx as usize, class);
          match state {
            PageListState::Partial => assert!(0 < meta.used && meta.used < meta.slot_cap),
            PageListState::Full => assert_eq!(meta.used, meta.slot_cap),
            _ => {
              assert_eq!((meta.used, meta.bump_cursor), (0, 0));
              assert_eq!((meta.inline_bits, meta.free_head_off), (0, 0));
              empty += 1;
            }
          }
          self.verify_page(meta, at_hand);
          used += meta.used as usize;
          pages.push(Page {
            granule: meta.granule_start,
            id,
            class,
            descriptor,
          });
          (before, id) = (id, meta.next);
        }
      }
      assert_eq!(self.empty_count[class], empty);
    }
    assert_eq!(self.owned_pages, pages.len());
    assert_eq!(self.live_allocs, used);
    pages
  }

  /// Checks that the bits of a page name every slot that has come back, and nothing else.
  fn verify_page(&self, meta: &SlabMeta, at_hand: &BTreeSet<usize>) {
    let geom = ClassTable::<C>::SHARED_GEOM[meta.class_idx as usize];
    assert_eq!((meta.tier, meta.l1_words), (geom.tier, geom.l1_words));
    assert_eq!(
      (meta.slot_size, meta.slot_cap),
      (geom.slot_size, geom.slot_cap)
    );
    assert_eq!(meta.data_origin, geom.data_origin);

    let written = meta.free_head_off as usize;
    let summaries = meta.l1_words as usize;
    let read = |word: usize| {
      assert!(
        word < written,
        "a bit stands for a word that was never written"
      );
      // SAFETY: The first `written` words of the page are written.
      unsafe { self.access().read_bitmap_u64(meta.page_base, word * 8) }
    };
    // The words of the slots that have a bit, by the levels above them.
    let words: Vec<(usize, u64)> = match meta.tier {
      BitmapTier::TierA => {
        assert_eq!(written, 0);
        vec![(0, meta.inline_bits)]
      }
      BitmapTier::TierB => ones(meta.inline_bits)
        .map(|word| (word, read(word)))
        .collect(),
      BitmapTier::TierC => ones(meta.inline_bits)
        .flat_map(|group| {
          let summary = read(group);
          assert_ne!(summary, 0);
          ones(summary).map(move |bit| group * 64 + bit)
        })
        .map(|word| (word, read(summaries + word)))
        .collect(),
    };
    if meta.tier != BitmapTier::TierA {
      assert!(words.iter().all(|&(_, bits)| bits != 0));
      // No written word has a bit that the levels above do not know.
      let has_bits = (summaries..written).filter(|&word| read(word) != 0).count();
      assert_eq!(has_bits, words.len());
      let groups = (0..summaries.min(written))
        .filter(|&word| read(word) != 0)
        .count();
      assert_eq!(
        groups,
        if summaries == 0 {
          0
        } else {
          meta.inline_bits.count_ones() as usize
        }
      );
    }

    let free: BTreeSet<usize> = words
      .into_iter()
      .flat_map(|(word, bits)| ones(bits).map(move |bit| word * 64 + bit))
      .collect();
    // The rest of the page is new.
    assert!(meta.bump_cursor <= meta.slot_cap);
    assert!(
      free
        .last()
        .is_none_or(|&slot| slot < meta.bump_cursor as usize)
    );
    assert_eq!(meta.used as usize + free.len(), meta.bump_cursor as usize);

    let first = meta.page_base.addr().get() + meta.data_origin as usize;
    let size = meta.slot_size as usize;
    for &addr in at_hand.range(first..first + meta.slot_cap as usize * size) {
      assert!(
        (addr - first).is_multiple_of(size),
        "a block at hand is not a slot"
      );
      let slot = (addr - first) / size;
      assert!(
        slot < meta.bump_cursor as usize,
        "a block at hand was never handed out"
      );
      assert!(!free.contains(&slot), "a block at hand is free in its page");
    }
  }
}
