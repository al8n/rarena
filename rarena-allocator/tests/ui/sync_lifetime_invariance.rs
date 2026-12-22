use rarena_allocator::mem::{SyncHybridArena, SyncHybridArenaHandle};

fn shorten_arena<'short>(a: SyncHybridArena<'static>) -> SyncHybridArena<'short> {
  a
}

fn shorten_handle<'short>(h: SyncHybridArenaHandle<'static>) -> SyncHybridArenaHandle<'short> {
  h
}

fn main() {
  let _ = (shorten_arena, shorten_handle);
}
