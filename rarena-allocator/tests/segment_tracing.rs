#![cfg(all(feature = "segment", feature = "std", feature = "tracing"))]

//! What a subscriber of `tracing` finds in the middle of an operation, and what it may do there.
//!
//! One test, because it needs the process for itself. As long as a process has a single subscriber,
//! `tracing` asks the one of the thread that comes first to a place in the code whether anybody wants its
//! events, and keeps the answer. Another test on another thread has no subscriber, and would switch the
//! place off for this one.

use std::{
  cell::{Cell, RefCell},
  rc::Rc,
};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{
  AnySegment, Buffer, FormatVersion, Freelist, LocalSegment, Position, SegmentOptions,
};
use tracing::{Event, Id, Metadata, Subscriber, span};

const LISTS: [Freelist; 2] = [Freelist::Optimistic, Freelist::Pessimistic];

const OPTIONS: SegmentOptions = SegmentOptions::new()
  .with_capacity(256)
  .with_unify(true)
  .with_format_version(FormatVersion::V0)
  .with_minimum_segment_size(1);

std::thread_local! {
  static ON_EVENT: RefCell<Option<Box<dyn FnMut()>>> = const { RefCell::new(None) };
}

/// Runs `operation`, and `on_event` at each of its events, but not at those that come from `on_event`
/// itself.
fn with_events<R>(on_event: impl FnMut() + 'static, operation: impl FnOnce() -> R) -> R {
  struct ThisThread;

  impl Subscriber for ThisThread {
    fn enabled(&self, _metadata: &Metadata<'_>) -> bool {
      true
    }

    fn new_span(&self, _span: &span::Attributes<'_>) -> Id {
      Id::from_u64(1)
    }

    fn record(&self, _span: &Id, _values: &span::Record<'_>) {}

    fn record_follows_from(&self, _span: &Id, _follows: &Id) {}

    fn event(&self, _event: &Event<'_>) {
      if let Some(mut on_event) = ON_EVENT.take() {
        on_event();
        ON_EVENT.set(Some(on_event));
      }
    }

    fn enter(&self, _span: &Id) {}

    fn exit(&self, _span: &Id) {}
  }

  ON_EVENT.set(Some(Box::new(on_event)));
  let result = tracing::subscriber::with_default(ThisThread, operation);
  ON_EVENT.set(None);
  result
}

/// A subscriber that allocates at the event of a rewind gets bytes that nobody touches any more.
fn a_rewind_is_over_before_its_event<A: AnySegment + 'static>() {
  for policy in LISTS {
    let arena = OPTIONS.with_freelist(policy).alloc::<A>().unwrap();
    let keep = arena.alloc_bytes(40).unwrap();
    let straddle = arena.alloc_bytes(40).unwrap();
    let mut tail = arena.alloc_bytes(48).unwrap();
    // SAFETY: `tail` stays detached and is reclaimed by the quiescent rewind below.
    unsafe { tail.detach() };
    assert_eq!(arena.allocated(), 160);
    drop(straddle);
    drop(keep);

    let retained = Rc::new(RefCell::new(None));
    let on_event = {
      let (arena, retained) = (arena.clone(), Rc::clone(&retained));
      move || {
        if retained.borrow().is_none() {
          assert_eq!(arena.allocated(), 96);
          let mut bytes = arena.alloc_bytes_owned(8).unwrap();
          bytes.set_len(8);
          bytes.fill(0xCC);
          *retained.borrow_mut() = Some(bytes);
        }
      }
    };
    // SAFETY: Exclusive quiescent access; no live references into `[96..160)`.
    with_events(on_event, || unsafe { arena.rewind(Position::Start(96)) });

    let retained = retained.take().expect("a rewind has an event");
    assert_eq!(retained.offset(), 96);
    assert_eq!(retained.capacity(), 8);
    assert_eq!(arena.allocated(), 104);

    let mut next = arena.alloc_bytes(64).unwrap();
    assert_eq!(next.offset(), 104);
    next.set_len(64);
    next.fill(0xDD);
    assert!(retained.iter().all(|&byte| byte == 0xCC));
  }
}

/// An allocation that splits a free segment has zeroed its bytes before it tells anybody.
fn a_split_zeroes_before_its_events() {
  for policy in LISTS {
    let arena = OPTIONS
      .with_zeroed(true)
      .with_freelist(policy)
      .alloc::<LocalSegment<'static>>()
      .unwrap();
    let mut dirty = arena.alloc_bytes(128).unwrap();
    dirty.set_len(128);
    dirty.fill(0xA5);
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(dirty);

    let events = Rc::new(Cell::new(0));
    let on_event = {
      let (arena, events) = (arena.clone(), Rc::clone(&events));
      move || {
        events.set(events.get() + 1);
        for offset in 40..72 {
          // SAFETY: `[40..72)` was zeroed prior to emitting the tracing event.
          let byte = unsafe { arena.get_u8(offset) }.unwrap();
          assert_eq!(byte, 0, "a subscriber sees an old byte at {offset}");
        }
      }
    };
    let got = with_events(on_event, || arena.alloc_bytes(32).unwrap());

    assert!(events.get() >= 2);
    assert_eq!(got.offset(), 40);
    assert_eq!(got.capacity(), 32);
  }
}

#[test]
fn a_subscriber_in_the_middle_of_an_operation() {
  a_rewind_is_over_before_its_event::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  a_rewind_is_over_before_its_event::<Segment<'static>>();
  a_split_zeroes_before_its_events();
}
