//! The offset arenas, one way against another. `v1` and `v0` in a name are the file formats, with the
//! way that belongs to each. With v1, memory is not zeroed, and a node, its key and its value come from a
//! `SubBump` at once. With v0, each of them is an allocation of its own, and zeroed. In O4, only the free
//! lists differ. All of it is the code of today, so no ratio here is one to an older release.

use core::{hint::black_box, num::NonZeroU32, ptr};
use std::{
  sync::{
    Arc,
    atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
  },
  thread,
  time::Instant,
};

use rarena_allocator::segment::{
  __private::measure_v1_freelist_steps, AnySegment, Buffer, ContiguousLayout, FormatVersion,
  Freelist, LocalSegment, Segment, SegmentOptions,
};

const GOLDEN: u64 = 0x9E37_79B9_7F4A_7C15;
const ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;

const O1_SEED: u64 = 0x5241_5245_4E41_0101;
const O1_REF_CHECKSUM: u64 = 0xCD48_DC75_8151_EDC4;
const O1_COUNT: usize = 8_192;
const O1_ARENA_CAP: u32 = 4 * 1024 * 1024;
const O1_TAIL_XOR: u64 = 0xA5A5_5A5A_A5A5_5A5A;

const O2_SEED: u64 = 0x5241_5245_4E41_0102;
const O2_REF_CHECKSUM: u64 = 0x5836_A772_25C1_F443;
const O2_NODES: usize = 4_096;
const O2_READS: usize = 16_384;
const O2_ARENA_CAP: u32 = 4 * 1024 * 1024;
const O2_TOWER_XOR: u64 = 0x1111_2222_3333_4444;
const O2_KEY_XOR: u64 = 0x5555_AAAA_5555_AAAA;
const O2_VAL_XOR: u64 = 0xFFFF_0000_FFFF_0000;

const O3_SEED_BASE: u64 = 0x5241_5245_4E41_0103;
const O3_REF_CHECKSUM: u64 = 0x2440_A542_639E_32CD;
const O3_THREADS: usize = 4;
const O3_PER_THREAD: usize = 4_096;
const O3_ARENA_CAP: u32 = 16 * 1024 * 1024;

const O4_SEED: u64 = 0x5241_5245_4E41_0104;
const O4_REF_CHECKSUM: u64 = 0x6F3F_BD15_DF96_2D08;
const O4_PRE_FREE: usize = 1_024;
const O4_RING_LEN: usize = 64;
const O4_CHURN_STEPS: usize = 4_096;
const O4_ARENA_CAP: u32 = 4 * 1024 * 1024;
const O4_TAIL_XOR: u64 = 0x3C3C_C3C3_3C3C_C3C3;

#[derive(Clone, Copy)]
struct SplitMix64 {
  state: u64,
}

impl SplitMix64 {
  #[inline]
  const fn new(seed: u64) -> Self {
    Self { state: seed }
  }

  #[inline]
  fn next(&mut self) -> u64 {
    self.state = self.state.wrapping_add(GOLDEN);
    let mut z = self.state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
  }
}

#[inline]
const fn fold(acc: u64, tag: u64) -> u64 {
  acc.rotate_left(7).wrapping_add(tag).wrapping_mul(GOLDEN)
}

#[inline]
const fn log_u(u: u64, min_exp: u32, max_exp: u32) -> u32 {
  let span = (max_exp - min_exp + 1) as u64;
  let exp = min_exp + ((u >> 56) % span) as u32;
  if exp == max_exp {
    1u32 << max_exp
  } else {
    let base = 1u32 << exp;
    let frac = ((base as u64 * (u & 0xFFFF)) >> 16) as u32;
    (base + frac + 7) & !7
  }
}

#[inline]
const fn draw_height(mut rh: u64) -> u32 {
  let mut h = 1u32;
  while h < 12 && (rh & 3) == 0 {
    h += 1;
    rh >>= 2;
  }
  h
}

#[inline]
unsafe fn write_u64_unaligned(base: *mut u8, offset: u32, val: u64) {
  // SAFETY: Caller guarantees `[offset..offset + 8)` is exclusively owned within arena bounds.
  unsafe { ptr::write_unaligned(base.add(offset as usize).cast::<u64>(), val) };
}

#[inline]
unsafe fn read_u64_unaligned(base: *const u8, offset: u32) -> u64 {
  // SAFETY: Caller guarantees `[offset..offset + 8)` is initialized within arena bounds.
  unsafe { ptr::read_unaligned(base.add(offset as usize).cast::<u64>()) }
}

// --- O1: single-threaded uninit bump vs zeroed baseline ---

#[repr(C)]
#[derive(Clone, Copy)]
pub struct O1Req {
  sz: u32,
  tag: u64,
}

fn build_o1_reqs() -> Vec<O1Req> {
  const SIZES: [u32; 5] = [32, 64, 128, 256, 512];
  let mut rng = SplitMix64::new(O1_SEED);
  let mut reqs = Vec::with_capacity(O1_COUNT);
  for _ in 0..O1_COUNT {
    let r = rng.next();
    let sz = SIZES[(r % 5) as usize];
    let tag = rng.next();
    reqs.push(O1Req { sz, tag });
  }
  reqs
}

#[cold]
#[inline(never)]
fn err_alloc(label: &str, e: rarena_allocator::segment::Error) -> String {
  format!("{label} alloc failed: {e}")
}

#[cold]
#[inline(never)]
fn err_mismatch(label: &str, idx: usize) -> String {
  format!("{label} mismatch at {idx}")
}

#[cold]
#[inline(never)]
fn err_o3_mismatch(label: &str, tid: usize, idx: usize) -> String {
  format!("{label} mismatch tid={tid} item={idx}")
}

fn run_o1_v1_sub_bump<const CORRUPT: bool>(
  arena: &Segment<'static>,
  sb: &mut rarena_allocator::segment::SubBump<'_, Segment<'static>>,
  reqs: &[O1Req],
) -> Result<u64, String> {
  let base = arena.raw_mut_ptr();
  let mut acc = ACC_INIT;
  for (i, &req) in reqs.iter().enumerate() {
    let vb = sb.alloc_uninit(req.sz).map_err(|e| err_alloc("O1 v1", e))?;
    let tail = req.tag ^ O1_TAIL_XOR;
    let tail_written = if CORRUPT && i == 0 { tail ^ 1 } else { tail };
    let off = vb.offset();
    // SAFETY: `vb` exclusively owns `[off..off + req.sz)` with `req.sz >= 32`.
    unsafe {
      write_u64_unaligned(base, off, req.tag);
      write_u64_unaligned(base, off + req.sz - 8, tail_written);
    }
    let _ = vb.commit();
    // SAFETY: Both 8-byte tags were just initialized above.
    let (h, t) = unsafe {
      (
        read_u64_unaligned(base, off),
        read_u64_unaligned(base, off + req.sz - 8),
      )
    };
    if h != req.tag || t != tail {
      return Err(err_mismatch("O1 tag", i));
    }
    acc = fold(acc, h);
    acc = fold(acc, t);
  }
  Ok(acc)
}

fn run_o1_v1_unsync<const CORRUPT: bool>(
  arena: &LocalSegment<'static>,
  reqs: &[O1Req],
) -> Result<u64, String> {
  let base = arena.raw_mut_ptr();
  let mut acc = ACC_INIT;
  for (i, &req) in reqs.iter().enumerate() {
    let vb = arena
      .alloc_uninit(req.sz)
      .map_err(|e| err_alloc("O1 unsync", e))?;
    let tail = req.tag ^ O1_TAIL_XOR;
    let tail_written = if CORRUPT && i == 0 { tail ^ 1 } else { tail };
    let off = vb.offset();
    // SAFETY: `vb` exclusively owns `[off..off + req.sz)` with `req.sz >= 32`.
    unsafe {
      write_u64_unaligned(base, off, req.tag);
      write_u64_unaligned(base, off + req.sz - 8, tail_written);
    }
    let _ = vb.commit();
    // SAFETY: Both 8-byte tags were just initialized above.
    let (h, t) = unsafe {
      (
        read_u64_unaligned(base, off),
        read_u64_unaligned(base, off + req.sz - 8),
      )
    };
    if h != req.tag || t != tail {
      return Err(err_mismatch("O1 unsync tag", i));
    }
    acc = fold(acc, h);
    acc = fold(acc, t);
  }
  Ok(acc)
}

fn run_o1_v0_zeroed<const CORRUPT: bool>(
  arena: &Segment<'static>,
  reqs: &[O1Req],
) -> Result<u64, String> {
  let base = arena.raw_mut_ptr();
  let mut acc = ACC_INIT;
  for (i, &req) in reqs.iter().enumerate() {
    let b = arena
      .alloc_bytes(req.sz)
      .map_err(|e| err_alloc("O1 v0", e))?;
    let tail = req.tag ^ O1_TAIL_XOR;
    let tail_written = if CORRUPT && i == 0 { tail ^ 1 } else { tail };
    let off = b.offset() as u32;
    // SAFETY: `b` exclusively owns `[off..off + req.sz)` (auto-detached under `Freelist::Discard`).
    unsafe {
      write_u64_unaligned(base, off, req.tag);
      write_u64_unaligned(base, off + req.sz - 8, tail_written);
    }
    drop(b);
    // SAFETY: Both 8-byte tags were just initialized above.
    let (h, t) = unsafe {
      (
        read_u64_unaligned(base, off),
        read_u64_unaligned(base, off + req.sz - 8),
      )
    };
    if h != req.tag || t != tail {
      return Err(err_mismatch("O1 v0 tag", i));
    }
    acc = fold(acc, h);
    acc = fold(acc, t);
  }
  Ok(acc)
}

// --- O2: skiplist contiguous layout vs 3-way zeroed allocation ---

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct SklNode {
  tag: u64,
  key_off: u32,
  key_len: u32,
  val_off: u32,
  val_len: u32,
  height: u32,
  _pad: u32,
}

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct TowerSlot(u64);

#[derive(Clone, Copy)]
pub struct O2Spec {
  height: u32,
  key_len: u32,
  val_len: u32,
  tag: u64,
}

fn build_o2_workload() -> (Vec<O2Spec>, Vec<usize>) {
  let mut rng = SplitMix64::new(O2_SEED);
  let mut specs = Vec::with_capacity(O2_NODES);
  for _ in 0..O2_NODES {
    let rh = rng.next();
    let rk = rng.next();
    let rv = rng.next();
    let tag = rng.next();
    specs.push(O2Spec {
      height: draw_height(rh),
      key_len: 16 + (rk % 49) as u32,
      val_len: 32 + (rv % 225) as u32,
      tag,
    });
  }
  let mut reads = Vec::with_capacity(O2_READS);
  for _ in 0..O2_READS {
    reads.push((rng.next() & 4095) as usize);
  }
  (specs, reads)
}

#[inline]
fn verify_o2_reads(
  base: *const u8,
  handles: &[u32; O2_NODES],
  reads: &[usize],
) -> Result<u64, String> {
  let mut acc = ACC_INIT;
  for &idx in reads {
    let node_off = handles[idx & (O2_NODES - 1)];
    // SAFETY: `node_off` is 8-byte aligned and points to an initialized `SklNode` followed by
    // `TowerSlot[0]`, and `node.key_off` / `node.val_off` point to initialized key and value tags.
    let (node_tag, height, tower0_tag, key_tag, val_tag) = unsafe {
      let node = &*base.add(node_off as usize).cast::<SklNode>();
      let tower_off = node_off + core::arena::size_of::<SklNode>() as u32;
      (
        node.tag,
        node.height,
        read_u64_unaligned(base, tower_off),
        read_u64_unaligned(base, node.key_off),
        read_u64_unaligned(base, node.val_off),
      )
    };
    let exp_tower = node_tag ^ ((height as u64) << 32) ^ O2_TOWER_XOR;
    let exp_key = node_tag ^ O2_KEY_XOR;
    let exp_val = node_tag ^ O2_VAL_XOR;
    if tower0_tag != exp_tower || key_tag != exp_key || val_tag != exp_val {
      return Err(err_mismatch("O2 read", idx));
    }
    acc = fold(acc, node_tag);
    acc = fold(acc, tower0_tag);
    acc = fold(acc, key_tag);
    acc = fold(acc, val_tag);
  }
  Ok(acc)
}

fn insert_o2_v1_sub_bump<const CORRUPT: bool>(
  arena: &Segment<'static>,
  sb: &mut rarena_allocator::segment::SubBump<'_, Segment<'static>>,
  specs: &[O2Spec],
  handles: &mut [u32; O2_NODES],
) -> Result<(), String> {
  let base = arena.raw_mut_ptr();
  for (i, &spec) in specs.iter().enumerate() {
    let (layout, p_node) = ContiguousLayout::new().push_typed::<SklNode>().unwrap();
    let (layout, p_tower) = layout.push_slice::<TowerSlot>(spec.height).unwrap();
    let (layout, p_key) = layout.push_bytes(spec.key_len).unwrap();
    let (layout, p_val) = layout.push_bytes(spec.val_len).unwrap();

    let mut res = sb
      .alloc_contiguous(&layout)
      .map_err(|e| err_alloc("O2 v1", e))?;

    let node_off = res.part_offset(p_node).unwrap();
    let key_off = res.part_offset(p_key).unwrap();
    let val_off = res.part_offset(p_val).unwrap();

    let tower0_tag = spec.tag ^ ((spec.height as u64) << 32) ^ O2_TOWER_XOR;
    let key_tag = spec.tag ^ O2_KEY_XOR;
    let mut val_tag = spec.tag ^ O2_VAL_XOR;
    if CORRUPT && i == 0 {
      val_tag ^= 1;
    }

    res
      .part_as_uninit_mut::<SklNode>(p_node)
      .unwrap()
      .write(SklNode {
        tag: spec.tag,
        key_off,
        key_len: spec.key_len,
        val_off,
        val_len: spec.val_len,
        height: spec.height,
        _pad: 0,
      });
    if let Some(slot0) = res
      .part_as_uninit_slice_mut::<TowerSlot>(p_tower)
      .unwrap()
      .first_mut()
    {
      slot0.write(TowerSlot(tower0_tag));
    }
    // SAFETY: `key_off..key_off + key_len` (`>= 16`) and `val_off..val_off + val_len` (`>= 32`) are exclusively owned.
    unsafe {
      write_u64_unaligned(base, key_off, key_tag);
      write_u64_unaligned(base, val_off, val_tag);
    }
    let _ = res.commit();
    handles[i] = node_off;
  }
  Ok(())
}

fn run_o2_v1_sub_bump<const CORRUPT: bool>(
  arena: &Segment<'static>,
  sb: &mut rarena_allocator::segment::SubBump<'_, Segment<'static>>,
  specs: &[O2Spec],
  reads: &[usize],
  handles: &mut [u32; O2_NODES],
) -> Result<u64, String> {
  insert_o2_v1_sub_bump::<CORRUPT>(arena, sb, specs, handles)?;
  verify_o2_reads(arena.raw_ptr(), handles, reads)
}

fn run_o2_v1_direct<const CORRUPT: bool>(
  arena: &Segment<'static>,
  specs: &[O2Spec],
  reads: &[usize],
  handles: &mut [u32; O2_NODES],
) -> Result<u64, String> {
  let base = arena.raw_mut_ptr();
  for (i, &spec) in specs.iter().enumerate() {
    let (layout, p_node) = ContiguousLayout::new().push_typed::<SklNode>().unwrap();
    let (layout, p_tower) = layout.push_slice::<TowerSlot>(spec.height).unwrap();
    let (layout, p_key) = layout.push_bytes(spec.key_len).unwrap();
    let (layout, p_val) = layout.push_bytes(spec.val_len).unwrap();

    let mut res = arena
      .alloc_contiguous(&layout)
      .map_err(|e| err_alloc("O2 direct", e))?;

    let node_off = res.part_offset(p_node).unwrap();
    let key_off = res.part_offset(p_key).unwrap();
    let val_off = res.part_offset(p_val).unwrap();

    let tower0_tag = spec.tag ^ ((spec.height as u64) << 32) ^ O2_TOWER_XOR;
    let key_tag = spec.tag ^ O2_KEY_XOR;
    let mut val_tag = spec.tag ^ O2_VAL_XOR;
    if CORRUPT && i == 0 {
      val_tag ^= 1;
    }

    res
      .part_as_uninit_mut::<SklNode>(p_node)
      .unwrap()
      .write(SklNode {
        tag: spec.tag,
        key_off,
        key_len: spec.key_len,
        val_off,
        val_len: spec.val_len,
        height: spec.height,
        _pad: 0,
      });
    if let Some(slot0) = res
      .part_as_uninit_slice_mut::<TowerSlot>(p_tower)
      .unwrap()
      .first_mut()
    {
      slot0.write(TowerSlot(tower0_tag));
    }
    // SAFETY: `key_off..key_off + key_len` (`>= 16`) and `val_off..val_off + val_len` (`>= 32`) are exclusively owned.
    unsafe {
      write_u64_unaligned(base, key_off, key_tag);
      write_u64_unaligned(base, val_off, val_tag);
    }
    let _ = res.commit();
    handles[i] = node_off;
  }
  verify_o2_reads(base, handles, reads)
}

fn insert_o2_v0_3way<const CORRUPT: bool>(
  arena: &Segment<'static>,
  specs: &[O2Spec],
  handles: &mut [u32; O2_NODES],
) -> Result<(), String> {
  const BATCH: usize = 64;
  let base = arena.raw_mut_ptr();
  let mut key_offs = [0u32; BATCH];
  let mut val_offs = [0u32; BATCH];

  // Process in 64-entry batches across 3 separate allocation phases, matching concurrent
  // 3-allocation placement where Node+Tower, Key, and Value land on separate cache lines.
  for (chunk_idx, chunk) in specs.chunks(BATCH).enumerate() {
    let base_idx = chunk_idx * BATCH;
    for (j, &spec) in chunk.iter().enumerate() {
      let kb = arena
        .alloc_bytes(spec.key_len)
        .map_err(|e| err_alloc("O2 v0 key", e))?;
      let koff = kb.offset() as u32;
      // SAFETY: Exclusive key span (`key_len >= 16`, auto-detached under `Freelist::Discard`).
      unsafe { write_u64_unaligned(base, koff, spec.tag ^ O2_KEY_XOR) };
      key_offs[j] = koff;
    }
    for (j, &spec) in chunk.iter().enumerate() {
      let vb = arena
        .alloc_bytes(spec.val_len)
        .map_err(|e| err_alloc("O2 v0 val", e))?;
      let voff = vb.offset() as u32;
      let mut val_tag = spec.tag ^ O2_VAL_XOR;
      if CORRUPT && base_idx + j == 0 {
        val_tag ^= 1;
      }
      // SAFETY: Exclusive value span (`val_len >= 32`, auto-detached under `Freelist::Discard`).
      unsafe { write_u64_unaligned(base, voff, val_tag) };
      val_offs[j] = voff;
    }
    for (j, &spec) in chunk.iter().enumerate() {
      let nb = arena
        .alloc_aligned_bytes::<SklNode>(spec.height * 8)
        .map_err(|e| err_alloc("O2 v0 node", e))?;
      let node_off = nb.offset() as u32;
      let tower_off = node_off + core::arena::size_of::<SklNode>() as u32;
      let tower0_tag = spec.tag ^ ((spec.height as u64) << 32) ^ O2_TOWER_XOR;
      // SAFETY: Exclusive aligned node+tower span (`32 + height * 8`).
      unsafe {
        base
          .add(node_off as usize)
          .cast::<SklNode>()
          .write(SklNode {
            tag: spec.tag,
            key_off: key_offs[j],
            key_len: spec.key_len,
            val_off: val_offs[j],
            val_len: spec.val_len,
            height: spec.height,
            _pad: 0,
          });
        write_u64_unaligned(base, tower_off, tower0_tag);
      }
      handles[base_idx + j] = node_off;
    }
  }
  Ok(())
}

fn run_o2_v0_3way<const CORRUPT: bool>(
  arena: &Segment<'static>,
  specs: &[O2Spec],
  reads: &[usize],
  handles: &mut [u32; O2_NODES],
) -> Result<u64, String> {
  insert_o2_v0_3way::<CORRUPT>(arena, specs, handles)?;
  verify_o2_reads(arena.raw_ptr(), handles, reads)
}

// --- O3: 4-thread persistent-worker SubBump throughput ---

#[derive(Clone, Copy)]
enum O3Mode {
  SubBump16k,
  DirectContiguous,
  V0ThreeWayZeroed,
}

fn build_o3_thread_specs(tid: usize) -> Vec<O2Spec> {
  let seed = O3_SEED_BASE ^ (tid as u64).wrapping_mul(GOLDEN);
  let mut rng = SplitMix64::new(seed);
  let mut specs = Vec::with_capacity(O3_PER_THREAD);
  for _ in 0..O3_PER_THREAD {
    let rh = rng.next();
    let rk = rng.next();
    let rv = rng.next();
    let tag = rng.next();
    specs.push(O2Spec {
      height: draw_height(rh),
      key_len: 16 + (rk % 49) as u32,
      val_len: 32 + (rv % 225) as u32,
      tag,
    });
  }
  specs
}

fn run_o3_worker_once<const CORRUPT: bool>(
  arena: &Segment<'static>,
  mode: O3Mode,
  tid: usize,
  specs: &[O2Spec],
) -> Result<u64, String> {
  let base = arena.raw_mut_ptr();
  let mut acc = ACC_INIT ^ (tid as u64);

  match mode {
    O3Mode::SubBump16k => {
      let mut sb = arena
        .sub_bump(NonZeroU32::new(16 * 1024).unwrap())
        .map_err(|e| err_alloc("O3 sub_bump", e))?;
      for (i, &spec) in specs.iter().enumerate() {
        let (layout, p_node) = ContiguousLayout::new().push_typed::<SklNode>().unwrap();
        let (layout, p_tower) = layout.push_slice::<TowerSlot>(spec.height).unwrap();
        let (layout, p_key) = layout.push_bytes(spec.key_len).unwrap();
        let (layout, p_val) = layout.push_bytes(spec.val_len).unwrap();
        let mut res = sb
          .alloc_contiguous(&layout)
          .map_err(|e| err_alloc("O3 sb", e))?;
        let node_off = res.part_offset(p_node).unwrap();
        let key_off = res.part_offset(p_key).unwrap();
        let val_off = res.part_offset(p_val).unwrap();
        let exp_key = spec.tag ^ O2_KEY_XOR;
        let exp_val = spec.tag ^ O2_VAL_XOR;
        let key_written = if CORRUPT && tid == 0 && i == 0 {
          exp_key ^ 1
        } else {
          exp_key
        };
        res
          .part_as_uninit_mut::<SklNode>(p_node)
          .unwrap()
          .write(SklNode {
            tag: spec.tag,
            key_off,
            key_len: spec.key_len,
            val_off,
            val_len: spec.val_len,
            height: spec.height,
            _pad: 0,
          });
        let _ = p_tower;
        // SAFETY: Exclusive key/val spans within this reservation.
        unsafe {
          write_u64_unaligned(base, key_off, key_written);
          write_u64_unaligned(base, val_off, exp_val);
        }
        let _ = res.commit();
        // SAFETY: Tags were initialized above by this thread.
        let (nt, kt, vt) = unsafe {
          (
            read_u64_unaligned(base, node_off),
            read_u64_unaligned(base, key_off),
            read_u64_unaligned(base, val_off),
          )
        };
        if nt != spec.tag || kt != exp_key || vt != exp_val {
          return Err(err_o3_mismatch("O3", tid, i));
        }
        acc = fold(acc, nt);
        acc = fold(acc, kt);
        acc = fold(acc, vt);
      }
      let _ = sb.flush();
    }
    O3Mode::DirectContiguous => {
      for (i, &spec) in specs.iter().enumerate() {
        let (layout, p_node) = ContiguousLayout::new().push_typed::<SklNode>().unwrap();
        let (layout, _p_tower) = layout.push_slice::<TowerSlot>(spec.height).unwrap();
        let (layout, p_key) = layout.push_bytes(spec.key_len).unwrap();
        let (layout, p_val) = layout.push_bytes(spec.val_len).unwrap();
        let mut res = arena
          .alloc_contiguous(&layout)
          .map_err(|e| err_alloc("O3 direct", e))?;
        let node_off = res.part_offset(p_node).unwrap();
        let key_off = res.part_offset(p_key).unwrap();
        let val_off = res.part_offset(p_val).unwrap();
        let exp_key = spec.tag ^ O2_KEY_XOR;
        let exp_val = spec.tag ^ O2_VAL_XOR;
        let key_written = if CORRUPT && tid == 0 && i == 0 {
          exp_key ^ 1
        } else {
          exp_key
        };
        res
          .part_as_uninit_mut::<SklNode>(p_node)
          .unwrap()
          .write(SklNode {
            tag: spec.tag,
            key_off,
            key_len: spec.key_len,
            val_off,
            val_len: spec.val_len,
            height: spec.height,
            _pad: 0,
          });
        // SAFETY: Exclusive key/val spans within this reservation.
        unsafe {
          write_u64_unaligned(base, key_off, key_written);
          write_u64_unaligned(base, val_off, exp_val);
        }
        let _ = res.commit();
        // SAFETY: Tags were initialized above by this thread.
        let (nt, kt, vt) = unsafe {
          (
            read_u64_unaligned(base, node_off),
            read_u64_unaligned(base, key_off),
            read_u64_unaligned(base, val_off),
          )
        };
        if nt != spec.tag || kt != exp_key || vt != exp_val {
          return Err(err_o3_mismatch("O3 direct", tid, i));
        }
        acc = fold(acc, nt);
        acc = fold(acc, kt);
        acc = fold(acc, vt);
      }
    }
    O3Mode::V0ThreeWayZeroed => {
      for (i, &spec) in specs.iter().enumerate() {
        let kb = arena
          .alloc_bytes(spec.key_len)
          .map_err(|e| err_alloc("O3 v0 key", e))?;
        let vb = arena
          .alloc_bytes(spec.val_len)
          .map_err(|e| err_alloc("O3 v0 val", e))?;
        let nb = arena
          .alloc_aligned_bytes::<SklNode>(spec.height * 8)
          .map_err(|e| err_alloc("O3 v0 node", e))?;
        let node_off = nb.offset() as u32;
        let key_off = kb.offset() as u32;
        let val_off = vb.offset() as u32;
        let exp_key = spec.tag ^ O2_KEY_XOR;
        let exp_val = spec.tag ^ O2_VAL_XOR;
        let key_written = if CORRUPT && tid == 0 && i == 0 {
          exp_key ^ 1
        } else {
          exp_key
        };
        // SAFETY: Exclusive spans auto-detached under `Freelist::Discard`.
        unsafe {
          base
            .add(node_off as usize)
            .cast::<SklNode>()
            .write(SklNode {
              tag: spec.tag,
              key_off,
              key_len: spec.key_len,
              val_off,
              val_len: spec.val_len,
              height: spec.height,
              _pad: 0,
            });
          write_u64_unaligned(base, key_off, key_written);
          write_u64_unaligned(base, val_off, exp_val);
        }
        drop((kb, vb, nb));
        // SAFETY: Tags were initialized above by this thread.
        let (nt, kt, vt) = unsafe {
          (
            read_u64_unaligned(base, node_off),
            read_u64_unaligned(base, key_off),
            read_u64_unaligned(base, val_off),
          )
        };
        if nt != spec.tag || kt != exp_key || vt != exp_val {
          return Err(err_o3_mismatch("O3 v0", tid, i));
        }
        acc = fold(acc, nt);
        acc = fold(acc, kt);
        acc = fold(acc, vt);
      }
    }
  }

  Ok(acc)
}

fn make_o3_arena(mode: O3Mode) -> Segment<'static> {
  match mode {
    O3Mode::SubBump16k | O3Mode::DirectContiguous => SegmentOptions::new()
      .with_capacity(O3_ARENA_CAP)
      .with_freelist(Freelist::Discard)
      .alloc::<Segment<'static>>()
      .unwrap(),
    O3Mode::V0ThreeWayZeroed => SegmentOptions::new()
      .with_capacity(O3_ARENA_CAP)
      .with_format_version(FormatVersion::V0)
      .with_zeroed(true)
      .with_freelist(Freelist::Discard)
      .alloc::<Segment<'static>>()
      .unwrap(),
  }
}

#[repr(align(64))]
struct PadAtomU64(AtomicU64);

#[repr(align(64))]
struct PadAtomUsize(AtomicUsize);

struct O3SyncState {
  prep_epoch: PadAtomU64,
  ready: PadAtomUsize,
  start_epoch: PadAtomU64,
  done: PadAtomUsize,
  use_b: AtomicBool,
  stop: AtomicBool,
  results: [AtomicU64; O3_THREADS],
}

/// Shared 4-thread pool (`tid = 0` on main thread + 3 persistent workers) using two-phase
/// park/ready/start/done synchronization: workers park with zero CPU during untimed 16 MiB
/// arena clears, wake before the timer starts, and back off cleanly on preemption.
struct O3AbbaPool {
  arena_a: Segment<'static>,
  mode_a: O3Mode,
  arena_b: Segment<'static>,
  mode_b: O3Mode,
  specs0: Vec<O2Spec>,
  state: Arc<O3SyncState>,
  handles: Vec<thread::JoinHandle<()>>,
}

impl O3AbbaPool {
  fn new(mode_a: O3Mode, mode_b: O3Mode) -> Self {
    let arena_a = make_o3_arena(mode_a);
    let arena_b = make_o3_arena(mode_b);
    let specs0 = build_o3_thread_specs(0);
    let state = Arc::new(O3SyncState {
      prep_epoch: PadAtomU64(AtomicU64::new(0)),
      ready: PadAtomUsize(AtomicUsize::new(0)),
      start_epoch: PadAtomU64(AtomicU64::new(0)),
      done: PadAtomUsize(AtomicUsize::new(0)),
      use_b: AtomicBool::new(false),
      stop: AtomicBool::new(false),
      results: core::array::from_fn(|_| AtomicU64::new(0)),
    });
    let mut handles = Vec::with_capacity(O3_THREADS - 1);

    for tid in 1..O3_THREADS {
      let aa = arena_a.clone();
      let ab = arena_b.clone();
      let st = Arc::clone(&state);
      let specs = build_o3_thread_specs(tid);
      handles.push(thread::spawn(move || {
        let mut seen_prep = 0u64;
        let mut seen_start = 0u64;
        loop {
          let cur_prep = loop {
            let p = st.prep_epoch.0.load(Ordering::Acquire);
            if p != seen_prep {
              break p;
            }
            thread::park();
          };
          seen_prep = cur_prep;
          if st.stop.load(Ordering::Acquire) {
            break;
          }

          st.ready.0.fetch_add(1, Ordering::Release);
          let backoff = crossbeam_utils::Backoff::new();
          let cur_start = loop {
            let s = st.start_epoch.0.load(Ordering::Acquire);
            if s != seen_start {
              break s;
            }
            backoff.snooze();
          };
          seen_start = cur_start;
          if st.stop.load(Ordering::Acquire) {
            break;
          }

          let use_b = st.use_b.load(Ordering::Relaxed);
          let (arena, mode) = if use_b { (&ab, mode_b) } else { (&aa, mode_a) };
          let acc = run_o3_worker_once::<false>(arena, mode, tid, &specs).unwrap();
          st.results[tid].store(acc, Ordering::Relaxed);
          st.done.0.fetch_add(1, Ordering::Release);
        }
      }));
    }

    Self {
      arena_a,
      mode_a,
      arena_b,
      mode_b,
      specs0,
      state,
      handles,
    }
  }

  fn sample_ns(&self, use_b: bool) -> (f64, u64) {
    let (arena, mode) = if use_b {
      (&self.arena_b, self.mode_b)
    } else {
      (&self.arena_a, self.mode_a)
    };
    // SAFETY: Prior round completed (`done == O3_THREADS - 1` Acquire); workers are parked on `prep_epoch`.
    unsafe { arena.clear().unwrap() };
    self.state.use_b.store(use_b, Ordering::Relaxed);
    self.state.ready.0.store(0, Ordering::Relaxed);
    self.state.done.0.store(0, Ordering::Relaxed);

    self.state.prep_epoch.0.fetch_add(1, Ordering::Release);
    for h in &self.handles {
      h.thread().unpark();
    }
    let ready_backoff = crossbeam_utils::Backoff::new();
    while self.state.ready.0.load(Ordering::Acquire) < O3_THREADS - 1 {
      ready_backoff.snooze();
    }

    let t0 = Instant::now();
    self.state.start_epoch.0.fetch_add(1, Ordering::Release);
    let acc0 = run_o3_worker_once::<false>(arena, mode, 0, &self.specs0).unwrap();
    let done_backoff = crossbeam_utils::Backoff::new();
    while self.state.done.0.load(Ordering::Acquire) < O3_THREADS - 1 {
      done_backoff.snooze();
    }
    let elapsed = t0.elapsed().as_nanos() as f64;

    let mut final_acc = fold(ACC_INIT, acc0);
    for slot in self.state.results.iter().skip(1) {
      final_acc = fold(final_acc, slot.load(Ordering::Relaxed));
    }
    assert_eq!(final_acc, O3_REF_CHECKSUM, "O3 checksum mismatch");
    (elapsed, final_acc)
  }
}

impl Drop for O3AbbaPool {
  fn drop(&mut self) {
    self.state.stop.store(true, Ordering::Release);
    self.state.prep_epoch.0.fetch_add(1, Ordering::Release);
    self.state.start_epoch.0.fetch_add(1, Ordering::Release);
    for h in &self.handles {
      h.thread().unpark();
    }
    for h in self.handles.drain(..) {
      h.join().unwrap();
    }
  }
}

// --- O4: O(1) segregated freelist vs O(N) sorted list churn ---

#[derive(Clone, Copy)]
pub struct O4Req {
  sz: u32,
  tag: u64,
}

#[derive(Clone, Copy, Default)]
pub struct O4Slot {
  ptr_off: u32,
  mem_off: u32,
  mem_sz: u32,
  sz: u32,
  tag: u64,
}

struct O4Workload {
  pre_sizes: Vec<u32>,
  init_reqs: Vec<O4Req>,
  churn_reqs: Vec<O4Req>,
}

fn build_o4_workload() -> O4Workload {
  let mut rng = SplitMix64::new(O4_SEED);
  let mut pre_sizes = Vec::with_capacity(O4_PRE_FREE);
  for i in 0..O4_PRE_FREE {
    let r = rng.next();
    let sz = if i < O4_PRE_FREE / 2 {
      log_u(r, 5, 8)
    } else {
      log_u(r, 9, 13)
    };
    pre_sizes.push(sz);
  }
  let mut init_reqs = Vec::with_capacity(O4_RING_LEN);
  for _ in 0..O4_RING_LEN {
    let sz = log_u(rng.next(), 5, 8);
    let tag = rng.next();
    init_reqs.push(O4Req { sz, tag });
  }
  let mut churn_reqs = Vec::with_capacity(O4_CHURN_STEPS);
  for _ in 0..O4_CHURN_STEPS {
    let sz = log_u(rng.next(), 5, 8);
    let tag = rng.next();
    churn_reqs.push(O4Req { sz, tag });
  }
  O4Workload {
    pre_sizes,
    init_reqs,
    churn_reqs,
  }
}

fn prepopulate_o4(
  arena: &LocalSegment<'static>,
  wl: &O4Workload,
  pre_spans: &mut Vec<(u32, u32)>,
  ring: &mut [O4Slot; O4_RING_LEN],
  corrupt_victim0: bool,
) {
  // SAFETY: Untimed setup phase with exclusive arena access.
  unsafe { arena.clear().unwrap() };
  pre_spans.clear();

  // Align start cursor to 8 bytes so v1 reuse experiences zero alignment pad.
  let align_pad = (8 - (arena.allocated() % 8)) % 8;
  if align_pad > 0 {
    let _ = arena.alloc_uninit(align_pad as u32).unwrap().commit();
  }

  for &sz in &wl.pre_sizes {
    let span = arena.alloc_uninit(sz).unwrap().commit();
    pre_spans.push((span.memory_offset(), span.memory_size()));
    let _anchor = arena.alloc_uninit(8).unwrap().commit();
  }

  let rem = arena.remaining() as u32;
  if rem > 0 {
    let _pin = arena.alloc_uninit(rem).unwrap().commit();
  }
  assert_eq!(arena.remaining(), 0);

  for &(off, sz) in pre_spans.iter() {
    // SAFETY: Exclusively owned pre-population spans separated by live 8 B anchors.
    unsafe {
      let _ = arena.dealloc(off, sz);
    }
  }

  let base = arena.raw_mut_ptr();
  for (i, &req) in wl.init_reqs.iter().enumerate() {
    let span = arena.alloc_uninit(req.sz).unwrap().commit();
    let tail = req.tag ^ O4_TAIL_XOR;
    let tail_written = if corrupt_victim0 && i == 0 {
      tail ^ 1
    } else {
      tail
    };
    // SAFETY: Exclusive span of `req.sz >= 32` bytes.
    unsafe {
      write_u64_unaligned(base, span.offset(), req.tag);
      write_u64_unaligned(base, span.offset() + req.sz - 8, tail_written);
    }
    ring[i] = O4Slot {
      ptr_off: span.offset(),
      mem_off: span.memory_offset(),
      mem_sz: span.memory_size(),
      sz: req.sz,
      tag: req.tag,
    };
  }
}

fn run_o4_churn_timed(
  arena: &LocalSegment<'static>,
  churn_reqs: &[O4Req],
  ring: &mut [O4Slot; O4_RING_LEN],
) -> Result<u64, String> {
  let base = arena.raw_mut_ptr();
  let mut acc = ACC_INIT;
  for (step, &req) in churn_reqs.iter().enumerate() {
    let slot = step & (O4_RING_LEN - 1);
    let old = ring[slot];
    // SAFETY: Both 8-byte tags were initialized when `ring[slot]` was populated.
    let (oh, ot) = unsafe {
      (
        read_u64_unaligned(base, old.ptr_off),
        read_u64_unaligned(base, old.ptr_off + old.sz - 8),
      )
    };
    if oh != old.tag || ot != (old.tag ^ O4_TAIL_XOR) {
      return Err(format!("O4 victim tag mismatch at step {step}"));
    }
    acc = fold(acc, oh);

    // SAFETY: `old` is exclusively owned by this ring slot.
    unsafe {
      let _ = arena.dealloc(old.mem_off, old.mem_sz);
    }

    let span = arena
      .alloc_uninit(req.sz)
      .map_err(|e| format!("O4 alloc failed at step {step}: {e}"))?
      .commit();
    // SAFETY: Exclusive span of `req.sz >= 32` bytes.
    unsafe {
      write_u64_unaligned(base, span.offset(), req.tag);
      write_u64_unaligned(base, span.offset() + req.sz - 8, req.tag ^ O4_TAIL_XOR);
    }
    ring[slot] = O4Slot {
      ptr_off: span.offset(),
      mem_off: span.memory_offset(),
      mem_sz: span.memory_size(),
      sz: req.sz,
      tag: req.tag,
    };
  }
  Ok(acc)
}

fn drain_o4(
  arena: &LocalSegment<'static>,
  ring: &[O4Slot; O4_RING_LEN],
  mut acc: u64,
) -> Result<u64, String> {
  let base = arena.raw_ptr();
  for (slot, &old) in ring.iter().enumerate() {
    // SAFETY: Both 8-byte tags were initialized when `ring[slot]` was populated.
    let (oh, ot) = unsafe {
      (
        read_u64_unaligned(base, old.ptr_off),
        read_u64_unaligned(base, old.ptr_off + old.sz - 8),
      )
    };
    if oh != old.tag || ot != (old.tag ^ O4_TAIL_XOR) {
      return Err(format!("O4 drain mismatch at slot {slot}"));
    }
    acc = fold(acc, oh);
    // SAFETY: Exclusively owned ring slot.
    unsafe {
      let _ = arena.dealloc(old.mem_off, old.mem_sz);
    }
  }
  Ok(acc)
}

// --- Callgrind entrypoints (capture timed kernel only; setup happens outside) ---

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o1_v1(
  arena: &Segment<'static>,
  sb: &mut rarena_allocator::segment::SubBump<'_, Segment<'static>>,
  reqs: &[O1Req],
) -> u64 {
  black_box(run_o1_v1_sub_bump::<false>(arena, sb, reqs).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o1_v0(arena: &Segment<'static>, reqs: &[O1Req]) -> u64 {
  black_box(run_o1_v0_zeroed::<false>(arena, reqs).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o2_insert_v1(
  arena: &Segment<'static>,
  sb: &mut rarena_allocator::segment::SubBump<'_, Segment<'static>>,
  specs: &[O2Spec],
  handles: &mut [u32; O2_NODES],
) -> u32 {
  insert_o2_v1_sub_bump::<false>(arena, sb, specs, handles).unwrap();
  black_box(handles[O2_NODES - 1])
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o2_insert_v0(
  arena: &Segment<'static>,
  specs: &[O2Spec],
  handles: &mut [u32; O2_NODES],
) -> u32 {
  insert_o2_v0_3way::<false>(arena, specs, handles).unwrap();
  black_box(handles[O2_NODES - 1])
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o2_v1(
  arena: &Segment<'static>,
  sb: &mut rarena_allocator::segment::SubBump<'_, Segment<'static>>,
  specs: &[O2Spec],
  reads: &[usize],
  handles: &mut [u32; O2_NODES],
) -> u64 {
  black_box(run_o2_v1_sub_bump::<false>(arena, sb, specs, reads, handles).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o2_v0(
  arena: &Segment<'static>,
  specs: &[O2Spec],
  reads: &[usize],
  handles: &mut [u32; O2_NODES],
) -> u64 {
  black_box(run_o2_v0_3way::<false>(arena, specs, reads, handles).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o4_opt_v1(
  arena: &LocalSegment<'static>,
  reqs: &[O4Req],
  ring: &mut [O4Slot; O4_RING_LEN],
) -> u64 {
  black_box(run_o4_churn_timed(arena, reqs, ring).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o4_opt_v0(
  arena: &LocalSegment<'static>,
  reqs: &[O4Req],
  ring: &mut [O4Slot; O4_RING_LEN],
) -> u64 {
  black_box(run_o4_churn_timed(arena, reqs, ring).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o4_pess_v1(
  arena: &LocalSegment<'static>,
  reqs: &[O4Req],
  ring: &mut [O4Slot; O4_RING_LEN],
) -> u64 {
  black_box(run_o4_churn_timed(arena, reqs, ring).unwrap())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn callgrind_o4_pess_v0(
  arena: &LocalSegment<'static>,
  reqs: &[O4Req],
  ring: &mut [O4Slot; O4_RING_LEN],
) -> u64 {
  black_box(run_o4_churn_timed(arena, reqs, ring).unwrap())
}

// --- Verification mode (`--verify`) ---

fn run_verify() {
  // O1
  let o1_reqs = build_o1_reqs();
  let o1_a = SegmentOptions::new()
    .with_capacity(O1_ARENA_CAP)
    .with_freelist(Freelist::Discard)
    .alloc::<Segment<'static>>()
    .unwrap();
  let mut o1_sb = o1_a.sub_bump(NonZeroU32::new(16 * 1024).unwrap()).unwrap();
  assert_eq!(
    run_o1_v1_sub_bump::<false>(&o1_a, &mut o1_sb, &o1_reqs).unwrap(),
    O1_REF_CHECKSUM
  );
  let _ = o1_sb.flush();
  // SAFETY: Exclusive verify reset.
  unsafe { o1_a.clear().unwrap() };
  assert!(
    run_o1_v1_sub_bump::<true>(&o1_a, &mut o1_sb, &o1_reqs).is_err(),
    "O1 negative control MUST fail"
  );
  let _ = o1_sb.flush();

  let o1_u = SegmentOptions::new()
    .with_capacity(O1_ARENA_CAP)
    .with_freelist(Freelist::Discard)
    .alloc::<LocalSegment<'static>>()
    .unwrap();
  assert_eq!(
    run_o1_v1_unsync::<false>(&o1_u, &o1_reqs).unwrap(),
    O1_REF_CHECKSUM
  );

  let o1_v0 = SegmentOptions::new()
    .with_capacity(O1_ARENA_CAP)
    .with_format_version(FormatVersion::V0)
    .with_zeroed(true)
    .with_freelist(Freelist::Discard)
    .alloc::<Segment<'static>>()
    .unwrap();
  assert_eq!(
    run_o1_v0_zeroed::<false>(&o1_v0, &o1_reqs).unwrap(),
    O1_REF_CHECKSUM
  );

  // O2
  let (o2_specs, o2_reads) = build_o2_workload();
  let mut handles = Box::new([0u32; O2_NODES]);
  let o2_a = SegmentOptions::new()
    .with_capacity(O2_ARENA_CAP)
    .with_freelist(Freelist::Discard)
    .alloc::<Segment<'static>>()
    .unwrap();
  let mut o2_sb = o2_a.sub_bump(NonZeroU32::new(16 * 1024).unwrap()).unwrap();
  assert_eq!(
    run_o2_v1_sub_bump::<false>(&o2_a, &mut o2_sb, &o2_specs, &o2_reads, &mut handles).unwrap(),
    O2_REF_CHECKSUM
  );
  let _ = o2_sb.flush();
  // SAFETY: Exclusive verify reset.
  unsafe { o2_a.clear().unwrap() };
  assert!(
    run_o2_v1_sub_bump::<true>(&o2_a, &mut o2_sb, &o2_specs, &o2_reads, &mut handles).is_err(),
    "O2 negative control MUST fail"
  );
  let _ = o2_sb.flush();
  // SAFETY: Exclusive verify reset.
  unsafe { o2_a.clear().unwrap() };
  assert_eq!(
    run_o2_v1_direct::<false>(&o2_a, &o2_specs, &o2_reads, &mut handles).unwrap(),
    O2_REF_CHECKSUM
  );

  let o2_v0 = SegmentOptions::new()
    .with_capacity(O2_ARENA_CAP)
    .with_format_version(FormatVersion::V0)
    .with_zeroed(true)
    .with_freelist(Freelist::Discard)
    .alloc::<Segment<'static>>()
    .unwrap();
  assert_eq!(
    run_o2_v0_3way::<false>(&o2_v0, &o2_specs, &o2_reads, &mut handles).unwrap(),
    O2_REF_CHECKSUM
  );

  // O3
  for mode in [
    O3Mode::SubBump16k,
    O3Mode::DirectContiguous,
    O3Mode::V0ThreeWayZeroed,
  ] {
    let pool = O3AbbaPool::new(mode, mode);
    let (_, cks) = pool.sample_ns(false);
    assert_eq!(cks, O3_REF_CHECKSUM);
  }
  {
    let a = SegmentOptions::new()
      .with_capacity(O3_ARENA_CAP)
      .with_freelist(Freelist::Discard)
      .alloc::<Segment<'static>>()
      .unwrap();
    let t0_specs = build_o3_thread_specs(0);
    assert!(
      run_o3_worker_once::<true>(&a, O3Mode::SubBump16k, 0, &t0_specs).is_err(),
      "O3 negative control MUST fail"
    );
  }

  // O4 (both Optimistic & Pessimistic, both V1 & V0, plus negative control & O(1) op-counter)
  let o4_wl = build_o4_workload();
  let mut pre_spans = Vec::with_capacity(O4_PRE_FREE);
  let mut ring = [O4Slot::default(); O4_RING_LEN];
  for fl in [Freelist::Optimistic, Freelist::Pessimistic] {
    for ver in [FormatVersion::V1, FormatVersion::V0] {
      let arena = SegmentOptions::new()
        .with_capacity(O4_ARENA_CAP)
        .with_format_version(ver)
        .with_minimum_segment_size(16)
        .with_freelist(fl)
        .alloc::<LocalSegment<'static>>()
        .unwrap();
      prepopulate_o4(&arena, &o4_wl, &mut pre_spans, &mut ring, false);
      let mid = run_o4_churn_timed(&arena, &o4_wl.churn_reqs, &mut ring).unwrap();
      let final_acc = drain_o4(&arena, &ring, mid).unwrap();
      assert_eq!(
        final_acc, O4_REF_CHECKSUM,
        "O4 checksum mismatch ({fl:?}, {ver:?})"
      );
      if ver == FormatVersion::V1 {
        assert_eq!(
          arena.discarded(),
          0,
          "O4 v1 must maintain discarded == 0 ({fl:?})"
        );
      }

      prepopulate_o4(&arena, &o4_wl, &mut pre_spans, &mut ring, true);
      assert!(
        run_o4_churn_timed(&arena, &o4_wl.churn_reqs, &mut ring).is_err(),
        "O4 negative control MUST fail ({fl:?}, {ver:?})"
      );
    }

    for n in [64usize, 256, 1024, 4096] {
      let (max_steps, total_steps, discarded) = measure_v1_freelist_steps(n, fl);
      assert!(
        max_steps <= 17,
        "O4 op-counter exceeded 17 steps/op for {fl:?} N={n}: max_steps={max_steps}, total={total_steps}"
      );
      assert_eq!(
        discarded, 0,
        "O4 op-counter observed shrinkage for {fl:?} N={n}: discarded={discarded}"
      );
    }
  }

  println!("offset_perf --verify: OK");
  println!("  O1 checksum: 0x{O1_REF_CHECKSUM:016X}");
  println!("  O2 checksum: 0x{O2_REF_CHECKSUM:016X}");
  println!("  O3 checksum: 0x{O3_REF_CHECKSUM:016X}");
  println!("  O4 checksum: 0x{O4_REF_CHECKSUM:016X}");
}

// --- ABBA JSON runner (compatible with ci/abba_w3.py) ---

fn collect_abba_json(
  checksum: u64,
  max_blocks: usize,
  samples: usize,
  mut run_a: impl FnMut() -> f64,
  mut run_b: impl FnMut() -> f64,
) {
  // Warmup
  for _ in 0..3 {
    black_box(run_a());
    black_box(run_b());
  }

  let mut out = String::with_capacity(max_blocks * samples * 32);
  out.push_str(&format!(
    "{{\"checksum\":\"0x{checksum:016X}\",\"blocks\":["
  ));
  for blk in 0..max_blocks {
    if blk > 0 {
      out.push(',');
    }
    let mut a1 = Vec::with_capacity(samples);
    let mut b1 = Vec::with_capacity(samples);
    let mut b2 = Vec::with_capacity(samples);
    let mut a2 = Vec::with_capacity(samples);
    // One untimed transition warm-up at the start of each half-block eliminates deterministic
    // cold-cache spikes after switching from the other contender's multi-MiB arena.
    black_box(run_a());
    for _ in 0..samples {
      a1.push(run_a());
    }
    black_box(run_b());
    for _ in 0..samples {
      b1.push(run_b());
    }
    black_box(run_b());
    for _ in 0..samples {
      b2.push(run_b());
    }
    black_box(run_a());
    for _ in 0..samples {
      a2.push(run_a());
    }
    let fmt_arr = |vals: &[f64]| -> String {
      let mut s = String::from("[");
      for (i, v) in vals.iter().enumerate() {
        if i > 0 {
          s.push(',');
        }
        s.push_str(&format!("{v:.2}"));
      }
      s.push(']');
      s
    };
    out.push_str(&format!(
      "{{\"a1\":{},\"b1\":{},\"b2\":{},\"a2\":{}}}",
      fmt_arr(&a1),
      fmt_arr(&b1),
      fmt_arr(&b2),
      fmt_arr(&a2)
    ));
  }
  out.push_str("]}");
  println!("{out}");
}

fn run_abba(contender: &str, max_blocks: usize, samples: usize) {
  match contender {
    "o1_vs_v0" => {
      let reqs = build_o1_reqs();
      let a_arena = SegmentOptions::new()
        .with_capacity(O1_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let mut a_sb = a_arena
        .sub_bump(NonZeroU32::new(16 * 1024).unwrap())
        .unwrap();
      let b_arena = SegmentOptions::new()
        .with_capacity(O1_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      collect_abba_json(
        O1_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            let _ = a_sb.flush();
            // SAFETY: Exclusive untimed per-sample reset.
            unsafe { a_arena.clear().unwrap() };
            let t0 = Instant::now();
            let cks = run_o1_v1_sub_bump::<false>(&a_arena, &mut a_sb, &reqs).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            assert_eq!(cks, O1_REF_CHECKSUM);
          }
          dt
        },
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            // SAFETY: Exclusive untimed per-sample reset.
            unsafe { b_arena.clear().unwrap() };
            let t0 = Instant::now();
            let cks = run_o1_v0_zeroed::<false>(&b_arena, &reqs).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            assert_eq!(cks, O1_REF_CHECKSUM);
          }
          dt
        },
      );
    }
    "o1_unsync_vs_v0" => {
      let reqs = build_o1_reqs();
      let a_arena = SegmentOptions::new()
        .with_capacity(O1_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<LocalSegment<'static>>()
        .unwrap();
      let b_arena = SegmentOptions::new()
        .with_capacity(O1_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      collect_abba_json(
        O1_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            // SAFETY: Exclusive untimed per-sample reset.
            unsafe { a_arena.clear().unwrap() };
            let t0 = Instant::now();
            let cks = run_o1_v1_unsync::<false>(&a_arena, &reqs).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            assert_eq!(cks, O1_REF_CHECKSUM);
          }
          dt
        },
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            // SAFETY: Exclusive untimed per-sample reset.
            unsafe { b_arena.clear().unwrap() };
            let t0 = Instant::now();
            let cks = run_o1_v0_zeroed::<false>(&b_arena, &reqs).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            assert_eq!(cks, O1_REF_CHECKSUM);
          }
          dt
        },
      );
    }
    "o2_insert_vs_v0" => {
      let (specs, reads) = build_o2_workload();
      let mut handles_a = Box::new([0u32; O2_NODES]);
      let mut handles_b = Box::new([0u32; O2_NODES]);
      let a_arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let mut a_sb = a_arena
        .sub_bump(NonZeroU32::new(16 * 1024).unwrap())
        .unwrap();
      let b_arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      collect_abba_json(
        O2_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            let _ = a_sb.flush();
            // SAFETY: Exclusive untimed per-sample reset.
            unsafe { a_arena.clear().unwrap() };
            let t0 = Instant::now();
            insert_o2_v1_sub_bump::<false>(&a_arena, &mut a_sb, &specs, &mut handles_a).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            let cks = verify_o2_reads(a_arena.raw_ptr(), &handles_a, &reads).unwrap();
            assert_eq!(cks, O2_REF_CHECKSUM);
          }
          dt
        },
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            // SAFETY: Exclusive untimed per-sample reset.
            unsafe { b_arena.clear().unwrap() };
            let t0 = Instant::now();
            insert_o2_v0_3way::<false>(&b_arena, &specs, &mut handles_b).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            let cks = verify_o2_reads(b_arena.raw_ptr(), &handles_b, &reads).unwrap();
            assert_eq!(cks, O2_REF_CHECKSUM);
          }
          dt
        },
      );
    }
    "o2_vs_v0" => {
      let (specs, reads) = build_o2_workload();
      let mut handles_a = Box::new([0u32; O2_NODES]);
      let mut handles_b = Box::new([0u32; O2_NODES]);
      let a_arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let mut a_sb = a_arena
        .sub_bump(NonZeroU32::new(16 * 1024).unwrap())
        .unwrap();
      let b_arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      collect_abba_json(
        O2_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let _ = a_sb.flush();
          // SAFETY: Exclusive untimed per-sample reset.
          unsafe { a_arena.clear().unwrap() };
          let t0 = Instant::now();
          let cks =
            run_o2_v1_sub_bump::<false>(&a_arena, &mut a_sb, &specs, &reads, &mut handles_a)
              .unwrap();
          let dt = t0.elapsed().as_nanos() as f64;
          assert_eq!(cks, O2_REF_CHECKSUM);
          dt
        },
        || {
          // SAFETY: Exclusive untimed per-sample reset.
          unsafe { b_arena.clear().unwrap() };
          let t0 = Instant::now();
          let cks = run_o2_v0_3way::<false>(&b_arena, &specs, &reads, &mut handles_b).unwrap();
          let dt = t0.elapsed().as_nanos() as f64;
          assert_eq!(cks, O2_REF_CHECKSUM);
          dt
        },
      );
    }
    "o2_direct_vs_v0" => {
      let (specs, reads) = build_o2_workload();
      let mut handles_a = Box::new([0u32; O2_NODES]);
      let mut handles_b = Box::new([0u32; O2_NODES]);
      let a_arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let b_arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      collect_abba_json(
        O2_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          // SAFETY: Exclusive untimed per-sample reset.
          unsafe { a_arena.clear().unwrap() };
          let t0 = Instant::now();
          let cks = run_o2_v1_direct::<false>(&a_arena, &specs, &reads, &mut handles_a).unwrap();
          let dt = t0.elapsed().as_nanos() as f64;
          assert_eq!(cks, O2_REF_CHECKSUM);
          dt
        },
        || {
          // SAFETY: Exclusive untimed per-sample reset.
          unsafe { b_arena.clear().unwrap() };
          let t0 = Instant::now();
          let cks = run_o2_v0_3way::<false>(&b_arena, &specs, &reads, &mut handles_b).unwrap();
          let dt = t0.elapsed().as_nanos() as f64;
          assert_eq!(cks, O2_REF_CHECKSUM);
          dt
        },
      );
    }
    "o3_vs_v0" => {
      let pool = O3AbbaPool::new(O3Mode::SubBump16k, O3Mode::V0ThreeWayZeroed);
      collect_abba_json(
        O3_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let mut dt = 0.0;
          for _ in 0..8 {
            dt += pool.sample_ns(false).0;
          }
          dt
        },
        || {
          let mut dt = 0.0;
          for _ in 0..8 {
            dt += pool.sample_ns(true).0;
          }
          dt
        },
      );
    }
    "o3_vs_direct" => {
      let pool = O3AbbaPool::new(O3Mode::SubBump16k, O3Mode::DirectContiguous);
      collect_abba_json(
        O3_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let mut dt = 0.0;
          for _ in 0..8 {
            dt += pool.sample_ns(false).0;
          }
          dt
        },
        || {
          let mut dt = 0.0;
          for _ in 0..8 {
            dt += pool.sample_ns(true).0;
          }
          dt
        },
      );
    }
    "o4_opt" | "o4_pess" => {
      let fl = if contender == "o4_opt" {
        Freelist::Optimistic
      } else {
        Freelist::Pessimistic
      };
      let wl = build_o4_workload();
      let mut pre_spans_a = Vec::with_capacity(O4_PRE_FREE);
      let mut ring_a = [O4Slot::default(); O4_RING_LEN];
      let mut pre_spans_b = Vec::with_capacity(O4_PRE_FREE);
      let mut ring_b = [O4Slot::default(); O4_RING_LEN];
      let a_arena = SegmentOptions::new()
        .with_capacity(O4_ARENA_CAP)
        .with_format_version(FormatVersion::V1)
        .with_minimum_segment_size(16)
        .with_freelist(fl)
        .alloc::<LocalSegment<'static>>()
        .unwrap();
      let b_arena = SegmentOptions::new()
        .with_capacity(O4_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_minimum_segment_size(16)
        .with_freelist(fl)
        .alloc::<LocalSegment<'static>>()
        .unwrap();
      collect_abba_json(
        O4_REF_CHECKSUM,
        max_blocks,
        samples,
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            prepopulate_o4(&a_arena, &wl, &mut pre_spans_a, &mut ring_a, false);
            let t0 = Instant::now();
            let mid = run_o4_churn_timed(&a_arena, &wl.churn_reqs, &mut ring_a).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            let final_acc = drain_o4(&a_arena, &ring_a, mid).unwrap();
            assert_eq!(final_acc, O4_REF_CHECKSUM);
          }
          dt
        },
        || {
          let mut dt = 0.0;
          for _ in 0..4 {
            prepopulate_o4(&b_arena, &wl, &mut pre_spans_b, &mut ring_b, false);
            let t0 = Instant::now();
            let mid = run_o4_churn_timed(&b_arena, &wl.churn_reqs, &mut ring_b).unwrap();
            dt += t0.elapsed().as_nanos() as f64;
            let final_acc = drain_o4(&b_arena, &ring_b, mid).unwrap();
            assert_eq!(final_acc, O4_REF_CHECKSUM);
          }
          dt
        },
      );
    }
    other => panic!("unknown --contender: {other}"),
  }
}

fn run_callgrind_case(case: &str) {
  match case {
    "o1_v1" => {
      let reqs = build_o1_reqs();
      let arena = SegmentOptions::new()
        .with_capacity(O1_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let mut sb = arena.sub_bump(NonZeroU32::new(16 * 1024).unwrap()).unwrap();
      assert_eq!(callgrind_o1_v1(&arena, &mut sb, &reqs), O1_REF_CHECKSUM);
    }
    "o1_v0" => {
      let reqs = build_o1_reqs();
      let arena = SegmentOptions::new()
        .with_capacity(O1_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      assert_eq!(callgrind_o1_v0(&arena, &reqs), O1_REF_CHECKSUM);
    }
    "o2_insert_v1" => {
      let (specs, reads) = build_o2_workload();
      let mut handles = Box::new([0u32; O2_NODES]);
      let arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let mut sb = arena.sub_bump(NonZeroU32::new(16 * 1024).unwrap()).unwrap();
      let _ = callgrind_o2_insert_v1(&arena, &mut sb, &specs, &mut handles);
      assert_eq!(
        verify_o2_reads(arena.raw_ptr(), &handles, &reads).unwrap(),
        O2_REF_CHECKSUM
      );
    }
    "o2_insert_v0" => {
      let (specs, reads) = build_o2_workload();
      let mut handles = Box::new([0u32; O2_NODES]);
      let arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let _ = callgrind_o2_insert_v0(&arena, &specs, &mut handles);
      assert_eq!(
        verify_o2_reads(arena.raw_ptr(), &handles, &reads).unwrap(),
        O2_REF_CHECKSUM
      );
    }
    "o2_v1" => {
      let (specs, reads) = build_o2_workload();
      let mut handles = Box::new([0u32; O2_NODES]);
      let arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      let mut sb = arena.sub_bump(NonZeroU32::new(16 * 1024).unwrap()).unwrap();
      assert_eq!(
        callgrind_o2_v1(&arena, &mut sb, &specs, &reads, &mut handles),
        O2_REF_CHECKSUM
      );
    }
    "o2_v0" => {
      let (specs, reads) = build_o2_workload();
      let mut handles = Box::new([0u32; O2_NODES]);
      let arena = SegmentOptions::new()
        .with_capacity(O2_ARENA_CAP)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_freelist(Freelist::Discard)
        .alloc::<Segment<'static>>()
        .unwrap();
      assert_eq!(
        callgrind_o2_v0(&arena, &specs, &reads, &mut handles),
        O2_REF_CHECKSUM
      );
    }
    "o4_opt_v1" | "o4_opt_v0" | "o4_pess_v1" | "o4_pess_v0" => {
      let fl = if case.starts_with("o4_opt") {
        Freelist::Optimistic
      } else {
        Freelist::Pessimistic
      };
      let ver = if case.ends_with("v1") {
        FormatVersion::V1
      } else {
        FormatVersion::V0
      };
      let wl = build_o4_workload();
      let mut pre_spans = Vec::with_capacity(O4_PRE_FREE);
      let mut ring = [O4Slot::default(); O4_RING_LEN];
      let arena = SegmentOptions::new()
        .with_capacity(O4_ARENA_CAP)
        .with_format_version(ver)
        .with_minimum_segment_size(16)
        .with_freelist(fl)
        .alloc::<LocalSegment<'static>>()
        .unwrap();
      prepopulate_o4(&arena, &wl, &mut pre_spans, &mut ring, false);
      let mid = match case {
        "o4_opt_v1" => callgrind_o4_opt_v1(&arena, &wl.churn_reqs, &mut ring),
        "o4_opt_v0" => callgrind_o4_opt_v0(&arena, &wl.churn_reqs, &mut ring),
        "o4_pess_v1" => callgrind_o4_pess_v1(&arena, &wl.churn_reqs, &mut ring),
        "o4_pess_v0" => callgrind_o4_pess_v0(&arena, &wl.churn_reqs, &mut ring),
        _ => unreachable!(),
      };
      assert_eq!(drain_o4(&arena, &ring, mid).unwrap(), O4_REF_CHECKSUM);
    }
    other => panic!("unknown --callgrind case: {other}"),
  }
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if args.iter().any(|a| a == "--verify") {
    run_verify();
    return;
  }

  if let Some(pos) = args.iter().position(|a| a == "--callgrind") {
    let case = args
      .get(pos + 1)
      .expect("missing case argument after --callgrind");
    run_callgrind_case(case);
    return;
  }

  if args.iter().any(|a| a == "--abba-json") {
    let mut contender = String::new();
    let mut max_blocks = 14usize;
    let mut samples = 100usize;
    let mut i = 0;
    while i < args.len() {
      match args[i].as_str() {
        "--contender" => {
          contender = args.get(i + 1).expect("missing --contender value").clone();
          i += 2;
        }
        "--max-blocks" => {
          max_blocks = args
            .get(i + 1)
            .expect("missing --max-blocks value")
            .parse()
            .unwrap();
          i += 2;
        }
        "--samples" => {
          samples = args
            .get(i + 1)
            .expect("missing --samples value")
            .parse()
            .unwrap();
          i += 2;
        }
        _ => i += 1,
      }
    }
    assert!(!contender.is_empty(), "--contender is required");
    run_abba(&contender, max_blocks, samples);
    return;
  }

  run_verify();
}
