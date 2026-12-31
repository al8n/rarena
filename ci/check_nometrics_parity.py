#!/usr/bin/env python3
"""Count the instructions of the workloads W1 to W6 with Callgrind, and judge them.

Three trees are built: this one, a copy whose metrics are stripped from the sources, and the merge
base. Each row of `ROWS` must
- take the same number of instructions as the stripped copy (`NoMetrics` costs nothing),
- take at most 1.02 times the instructions of the merge base, without and with metrics, unless this tree has
  another ceiling for it than the merge base,
- stay below its ceiling.
With metrics, the bench also has to say how many allocations they have counted.
"""

from __future__ import annotations

import argparse
import dataclasses
import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
import sys
from typing import Collection, Mapping, Sequence


@dataclasses.dataclass(frozen=True)
class Row:
    """A measured loop. Its symbol and its flag end in the name of a variant."""

    label: str
    bench: str
    symbol: str
    flag: str
    ceiling: int
    ceiling_detailed: int | None

    def ceilings(self) -> dict[str, int]:
        """The most instructions that each variant may take."""
        ceilings = {"nometrics": self.ceiling}
        if self.ceiling_detailed is not None:
            ceilings["detailed"] = self.ceiling_detailed
        return ceilings


# A ceiling is the count on `main`, plus 1%, rounded up to a thousand. The merge base lets 2% pass, so
# without ceilings a row could rise with every pull request. The 1% is for glibc, which picks its
# `memcpy` by the processor. A new one is a decision: it gets a commit that says what it buys, and in that
# pull request the ceiling alone holds the row.
ROWS = (
    Row("W1[Freelist]", "w1_slab", "rarena_w1_freelist_hot", "--callgrind", 142_000, 157_000),
    Row("W1[Hybrid]", "w1_slab", "rarena_w1_hybrid_hot", "--callgrind-hybrid", 144_000, 159_000),
    # The bench has this one without metrics only, and it is not compared with the stripped copy.
    Row("W1[Hybrid, TLS handle]", "w1_slab", "rarena_w1_tls_hybrid_hot", "--callgrind-tls", 179_000, None),
    Row("W2[Freelist]", "w2_churn", "rarena_w2_freelist_hot", "--callgrind", 358_000, 399_000),
    Row("W2[Hybrid]", "w2_churn", "rarena_w2_hybrid_hot", "--callgrind-hybrid", 380_000, 410_000),
    # An arena that is full, as a cache has it: it refuses again and again.
    Row("W2[Hybrid, full]", "w2_churn", "rarena_w2_full_hot", "--callgrind-full", 21_707_000, 23_444_000),
    Row("W3", "w3_epoch", "rarena_w3_hot", "--callgrind", 112_000, 148_000),
    Row("W3[Hybrid::epoch]", "w3_epoch", "rarena_w3_hybrid_hot", "--callgrind-hybrid", 112_000, 207_000),
    Row("W4", "w4_tlsf", "rarena_w4_hot", "--callgrind", 172_000, 185_000),
    Row("W4[Hybrid]", "w4_tlsf", "rarena_w4_hybrid_hot", "--callgrind-hybrid", 103_000, 109_000),
    Row("W5", "w5_overaligned", "rarena_w5_hot", "--callgrind", 1_183_000, 1_282_000),
    Row("W5[Hybrid]", "w5_overaligned", "rarena_w5_hybrid_hot", "--callgrind-hybrid", 681_000, 768_000),
    Row("W6[SyncHybrid 1T]", "w6_concurrent", "rarena_w6_sync_hybrid_hot", "--callgrind", 216_000, 286_000),
    # One thread on a shared arena, with drawers and without.
    Row("W8[own]", "w8_threads", "rarena_w8_own_hot", "--callgrind", 137_000, 227_000),
    Row("W8[own, no drawers]", "w8_threads", "rarena_w8_own_hot", "--callgrind-locked", 355_000, 369_000),
    # A full arena, in which another thread has a shard as well.
    Row("W8[full]", "w8_threads", "rarena_w8_full_hot", "--callgrind-full", 47_200_000, 47_000_000),
    # No granule is free, and the TLSF engine serves small blocks. The drawers do not look for a slot each time.
    Row("W8[small, in spans]", "w8_threads", "rarena_w8_spans_hot", "--callgrind-spans", 897_000, 882_000),
)

# The arenas whose size metrics must not change: the label, the bench and the flag that prints it.
SIZES = (
    ("LocalSlabArena", "w1_slab", "--print-nometrics-size"),
    ("LocalHybridArena", "w1_slab", "--print-hybrid-nometrics-size"),
    ("LocalEpochArena", "w3_epoch", "--print-nometrics-size"),
    ("LocalTlsfArena", "w4_tlsf", "--print-nometrics-size"),
    ("SyncHybridArena", "w6_concurrent", "--print-nometrics-size"),
)

MAX_BASE_RATIO = 1.02

# Every trace allocates hundreds of blocks. One or two come from a warm-up.
MIN_COUNTED = 100

EXPECTED_METRICS_GUARDS = (
    ("record_failed_alloc",),
    ("record_region_alloc",),
    ("record_fallback_alloc",),
    ("record_fallback_dealloc",),
    ("record_tail_lifo_hit",),
    ("record_region_dealloc",),
    ("record_global_to_global_realloc",),
    ("record_region_to_region_realloc", "record_tail_lifo_hit", "record_in_place_grow_hit"),
    ("record_tail_lifo_hit", "record_region_to_global_realloc", "record_region_to_region_realloc"),
)

# Whitespace is immaterial here, but every statement in a removed guard must
# be known. In particular, matching just the record_* calls could silently drop
# an unrelated side effect placed next to one of those calls.
EXPECTED_METRICS_BODIES = (
    "counts.metrics.record_failed_alloc();",
    "self.backend().counts_mut().metrics.record_region_alloc(layout.size(), block.len());",
    "counts.metrics.record_fallback_alloc(layout.size());",
    "counts.metrics.record_fallback_dealloc();",
    """
    let counts = self.backend().counts_mut();
    if tail_lifo_hit { counts.metrics.record_tail_lifo_hit(); }
    """,
    "counts.metrics.record_region_dealloc(len);",
    "self.backend().counts_mut().metrics.record_global_to_global_realloc(new.size());",
    """
    let metrics = &mut self.backend().counts_mut().metrics;
    metrics.record_region_to_region_realloc(prev_phys, new.size(), block.len());
    if tail_lifo_hit { metrics.record_tail_lifo_hit(); }
    if new.size() > old.size() { metrics.record_in_place_grow_hit(); }
    """,
    """
    let counts = self.backend().counts_mut();
    if tail_lifo_hit { counts.metrics.record_tail_lifo_hit(); }
    if TO_GLOBAL {
      counts.metrics.record_region_to_global_realloc(prev_phys, new.size());
    } else {
      counts.metrics.record_region_to_region_realloc(prev_phys, new.size(), block.len());
    }
    """,
)


def strip_metrics_from_local_rs(source: str) -> str:
    """Produce a genuinely uninstrumented local.rs with zero MetricsTracker field or calls."""
    out = source
    if out.count("  metrics: M,\n") != 1:
        raise ValueError("Expected exactly one Accounting metrics field")
    out = out.replace("  metrics: M,\n", "  _metrics: PhantomData<M>,\n", 1)

    # Remove the two metrics-only reads only in their expected methods,
    # immediately before the corresponding backend operation. A free reads the
    # length itself, and hands it to `freed`, whose body is a guard as well.
    read_pattern = re.compile(
        r"(?m)^    let prev_phys = if Self::METRICS_ENABLED \{\n"
        r"      // SAFETY: [^\n]+\n"
        r"      unsafe \{ self\.backend\(\)\.live_block_phys_len\((off|addr), old\) \}\n"
        r"    \} else \{\n      0\n    \};\n"
    )
    reads = list(read_pattern.finditer(out))
    dealloc_action, source_action = (
        "    let tail_lifo_hit = if E::EPOCH_VIEW {\n"
        f"      unsafe {{ self.backend().deallocate_epoch_region(off, old, {freed}) }}\n"
        "    } else {\n"
        f"      unsafe {{ self.backend().deallocate_region(off, old, {freed}) }}\n"
        "    };\n"
        for freed in ("freed", "|_, _| {}")
    )
    resize_action = (
        "    let in_place = if E::EPOCH_VIEW {\n"
        "      unsafe { self.backend().resize_in_place_epoch(addr, old, new, kind) }\n"
        "    } else {\n"
        "      unsafe { self.backend().resize_in_place(addr, old, new, kind) }\n"
        "    };\n"
    )
    actions = (resize_action, source_action)
    functions = (
        "  unsafe fn resize_in_region<const LAST: bool>(\n",
        "  unsafe fn relocate<const TO_GLOBAL: bool>(\n",
    )
    if len(reads) != 2 or [m.group(1) for m in reads] != ["addr", "off"]:
        raise ValueError("Unexpected metrics-only physical-length reads")
    for match, function, action in zip(reads, functions, actions):
        start = out.find(function)
        limit = out.find("\n  }\n", start) if start >= 0 else -1
        end = out.find(action, match.end())
        if (
            start < 0
            or not start < match.start() < end < limit
            or not re.fullmatch(r"(?:    // [^\n]*\n|\s*\n)*", out[match.end():end])
        ):
            raise ValueError("Metrics-only physical-length read moved from its expected location")
    out = read_pattern.sub("", out)

    guards = []
    bodies = []

    def remove_guard(match: re.Match[str]) -> str:
        calls = re.findall(r"\.\s*(record_[a-zA-Z0-9_]+)\s*\(", match.group("body"))
        guards.append(tuple(calls))
        bodies.append(re.sub(r"\s+", "", match.group("body")))
        return ""

    pattern = (
        r"(?m)^(?P<i> *)if Self::METRICS_ENABLED \{\n"
        r"(?P<body>(?:(?P=i) [^\n]*\n)+)(?P=i)\}\n(?!\s*else\b)"
    )
    out, count = re.subn(pattern, remove_guard, out)
    expected_bodies = tuple(re.sub(r"\s+", "", body) for body in EXPECTED_METRICS_BODIES)
    if (count != len(EXPECTED_METRICS_GUARDS) or tuple(guards) != EXPECTED_METRICS_GUARDS
            or tuple(bodies) != expected_bodies):
        raise ValueError(f"Unexpected metrics guards or recording calls: {guards}")
    for required in (
        "diagnostics", "fallback_live_allocs", "region_live_allocs", "deallocate_region",
        "deallocate_epoch_region", "allocate_region", "allocate_epoch_region",
        "resize_in_place", "resize_in_place_epoch", ".external(", "Global.",
    ):
        if out.count(required) != source.count(required):
            raise ValueError(f"Metrics stripping removed required accounting or allocator code: {required}")

    enabled = "  const METRICS_ENABLED: bool = <<E::Arena as Backend>::Tracker as MetricsTracker>::ENABLED;\n"
    if out.count(enabled) != 1:
        raise ValueError("Expected exactly one METRICS_ENABLED declaration")
    out = out.replace(enabled, "", 1)

    # Keep the deallocation and resize results while discarding their metrics-only tail flags.
    for action in (dealloc_action, source_action):
        if out.count(action) != 1:
            raise ValueError("Expected two region deallocation results")
        out = out.replace(action, action.replace("let tail_lifo_hit =", "let _ =", 1))
    in_place_bind = "    if let Some((block, tail_lifo_hit)) = in_place {\n"
    if out.count(in_place_bind) != 1:
        raise ValueError("Expected one in-place resize binding")
    out = out.replace(in_place_bind, "    if let Some((block, _)) = in_place {\n", 1)

    if re.search(r"\.\s*metrics\b|\bMETRICS_ENABLED\b|\btracks_metrics\b|\bprev_phys\b|\btail_lifo_hit\b", out):
        raise ValueError("Residual metrics instrumentation remained after stripping local.rs")
    # Keep the declaration intact, but reject any read, including fully-qualified calls.
    check_phys_len_items(out, 1)
    records = set(re.findall(r"\b(record_[a-zA-Z0-9_]+)\b", out))
    diagnostics = {"record_fallback", "record_hugepage_fallback", "record_oom", "record_purge"}
    if records - diagnostics or re.search(r"::\s*record_[a-zA-Z0-9_]+\b", out):
        raise ValueError(f"Unexpected recording calls remained: {sorted(records - diagnostics)}")
    return out


def check_phys_len_items(source: str, expected: int) -> None:
    """Refuse every mention of `live_block_phys_len` but its declaration and implementations."""
    if (
        len(re.findall(r"\blive_block_phys_len\b", source)) != expected
        or len(re.findall(r"(?m)^  unsafe fn live_block_phys_len\(", source)) != expected
    ):
        raise ValueError("Residual or unexpected metrics-only reference: live_block_phys_len")


def strip_metrics_from_inner_rs(source: str) -> str:
    """Produce the backends of the local arenas without the snapshot of a tracker."""
    snapshot = "      metrics: self.counts.metrics.snapshot(),\n"
    if source.count(snapshot) != 2:
        raise ValueError("Expected exactly two metrics snapshots")
    out = source.replace(snapshot, "      metrics: None,\n")
    reset = "    self.counts.metrics.record_reset();\n"
    if out.count(reset) != 2:
        raise ValueError("Expected exactly two resets of the metrics")
    out = out.replace(reset, "")
    if re.search(r"\.\s*metrics\b|\bMETRICS_ENABLED\b|\brecord_(?!hugepage_fallback\b|purge\b|scavenge\b)", out):
        raise ValueError("Residual metrics instrumentation remained after stripping local/inner.rs")
    check_phys_len_items(out, 2)
    return out


def strip_metrics_from_sync_rs(source: str) -> str:
    """Produce a genuinely uninstrumented sync.rs with zero MetricsTracker fields or calls."""
    out = source
    replacements = [
        ("  metrics: M,\n", "  _metrics: PhantomData<M>,\n", 1),
        ("        metrics: M::default(),\n", "        _metrics: PhantomData,\n", 1),
        (
            "  global_metrics: <StorageOf<C> as MetricsTracker>::GlobalSync,\n",
            "  _global_metrics: PhantomData<C::Metrics>,\n",
            1,
        ),
        (
            "      global_metrics: <StorageOf<C> as MetricsTracker>::GlobalSync::new(),\n",
            "      _global_metrics: PhantomData,\n",
            1,
        ),
        (
            "  const METRICS_ENABLED: bool = <C::Metrics as Metrics>::ENABLED;\n",
            "",
            1,
        ),
        (
            "    let is_realloc = Self::METRICS_ENABLED && (raw_off & REMOTE_REALLOC_FLAG) != 0;\n"
            "    let is_counted = Self::METRICS_ENABLED && (raw_off & REMOTE_COUNTED_FLAG) != 0;\n"
            "    let off = if Self::METRICS_ENABLED {\n"
            "      raw_off & !REMOTE_FLAGS\n"
            "    } else {\n"
            "      raw_off\n"
            "    };\n",
            "    let off = raw_off;\n",
            1,
        ),
        (
            "    if Self::METRICS_ENABLED && !is_counted {\n",
            "    if Self::METRICS_ENABLED {\n",
            1,
        ),
        (
            "    let prev_phys = match entry.decode(g) {\n",
            "    let _ = match entry.decode(g) {\n",
            1,
        ),
        (
            "                let prev_phys = unsafe {\n",
            "                let _ = unsafe {\n",
            2,
        ),
        (
            "                let tail_lifo_hit =\n",
            "                let _ =\n",
            1,
        ),
        (
            "        let (block, tail_lifo_hit) = in_place?;\n",
            "        let (block, _) = in_place?;\n",
            1,
        ),
        (
            "            let (prev_phys, tail_lifo_hit) = match owner {\n",
            "            let (_, _) = match owner {\n",
            1,
        ),
        (
            "        let raw_off = if Self::METRICS_ENABLED {\n"
            "          off | REMOTE_REALLOC_FLAG\n"
            "        } else {\n"
            "          off\n"
            "        };\n",
            "        let raw_off = off;\n",
            1,
        ),
        (
            "      let (block, prev_bytes) = self.pool.0.with(|pool| {\n",
            "      let (block, _) = self.pool.0.with(|pool| {\n",
            1,
        ),
        (
            "    let mut shard_metrics = if Self::METRICS_ENABLED {\n"
            "      Some(MetricsSnapshot::default())\n"
            "    } else {\n"
            "      None\n"
            "    };\n",
            "",
            1,
        ),
        (
            "    let metrics = self.global_metrics.finalize_snapshot(shard_metrics);\n",
            "    let metrics = None;\n",
            1,
        ),
        ("    self.global_metrics.record_reset();\n", "", 1),
        (
            "        if let Some(acc) = shard_metrics.as_mut() {\n"
            "          drawers.counts().add_to(acc);\n"
            "        }\n",
            "",
            1,
        ),
    ]
    for old, new, expected_count in replacements:
        if out.count(old) != expected_count:
            raise ValueError(
                f"Expected {expected_count} occurrences in sync.rs for {old!r}, found {out.count(old)}"
            )
        out = out.replace(old, new)

    # Remove metrics-only prev_phys read in try_in_place
    prev_phys_pat = re.compile(
        r"(?m)^        let prev_phys = if Self::METRICS_ENABLED \{\n"
        r"(?:          [^\n]*\n)+"
        r"        \} else \{\n"
        r"          0\n"
        r"        \};\n"
    )
    out, n_prev = prev_phys_pat.subn("", out)
    if n_prev != 1:
        raise ValueError(f"Expected 1 prev_phys metrics read in sync.rs, removed {n_prev}")

    # Remove stats() shard metrics aggregation guard
    stats_agg_pat = re.compile(
        r"(?m)^        if Self::METRICS_ENABLED\n"
        r"          && let \(Some\(acc\), Some\(snap\)\) = \(shard_metrics\.as_mut\(\), inner\.metrics\.snapshot\(\)\)\n"
        r"        \{\n"
        r"(?:          [^\n]*\n)+"
        r"        \}\n"
    )
    out, n_agg = stats_agg_pat.subn("", out)
    if n_agg != 1:
        raise ValueError(f"Expected 1 shard_metrics aggregation block in sync.rs, removed {n_agg}")

    allowed_methods = {
        "add_live",
        "sub_live",
        "apply_net_delta",
        "record_region_alloc",
        "record_region_dealloc",
        "record_region_to_region_realloc",
        "record_region_to_global_realloc",
        "record_tail_lifo_hit",
        "record_in_place_grow_hit",
        "record_global_region_alloc",
        "record_global_fallback_alloc",
        "record_global_fallback_dealloc",
        "record_global_region_dealloc",
        "record_global_region_to_region_realloc",
        "record_global_region_to_global_realloc",
        "record_global_to_global_realloc",
        "record_foreign_to_region_realloc_queued",
        "record_foreign_to_global_realloc_queued",
        "record_global_failed_alloc",
        "size",
        "len",
    }

    def remove_sync_guard(match: re.Match[str]) -> str:
        body = match.group("body")
        calls = re.findall(r"\.\s*([a-zA-Z0-9_]+)\s*\(", body)
        if not calls:
            raise ValueError(f"Empty sync.rs metrics guard body:\n{body}")
        unknown = [c for c in calls if c not in allowed_methods]
        if unknown or re.search(
            r"\b(diagnostics|fallback_live_allocs|huge_live_allocs|Global)\b", body
        ):
            raise ValueError(f"Unexpected call {unknown} inside sync.rs metrics guard:\n{body}")
        return ""

    guard_pat = re.compile(
        r"(?m)^(?P<i> *)if (?:RECORD_ALLOC && )?Self::METRICS_ENABLED \{\n"
        r"(?P<body>(?:(?P=i) [^\n]*\n)+)(?P=i)\}\n(?!\s*else\b)"
    )
    out, n_guards = guard_pat.subn(remove_sync_guard, out)
    if n_guards != 26:
        raise ValueError(f"Expected 26 metrics guards in sync.rs, removed {n_guards}")

    cell_start = out.index("impl<'a, C: Config> SyncCell<'a, C> {")
    cell_tail = out[cell_start:]
    if re.search(r"\bMETRICS_ENABLED\b|\bglobal_metrics\b|inner\.metrics\b", cell_tail):
        raise ValueError("Residual metrics instrumentation remained in SyncCell after stripping sync.rs")

    for required in (
        "diagnostics",
        "fallback_live_allocs",
        "huge_live_allocs",
        "slab.deallocate",
        "spans.deallocate",
        "epoch",
        "Global.",
    ):
        if out.count(required) != source.count(required):
            raise ValueError(f"Metrics stripping altered required sync.rs symbol count: {required}")

    return out


def strip_metrics_from_sync_drawers_rs(source: str) -> str:
    """Produce the drawers of the threads without the calls that count. What is left of the counts has no size."""
    out = source
    replacements = (
        (
            "  const SHORT_WAY: bool = Self::SLAB && !Self::METRICS_ENABLED && !cfg!(rarena_asan_poison);\n",
            "  const SHORT_WAY: bool = Self::SLAB && !cfg!(rarena_asan_poison);\n",
        ),
        (
            "      first = if SyncCell::<C>::METRICS_ENABLED {\n"
            "        link | REMOTE_COUNTED_FLAG\n"
            "      } else {\n"
            "        link\n"
            "      };\n",
            "      first = link;\n",
        ),
        (
            "    if RECORD && Self::METRICS_ENABLED {\n"
            "      drawers.counts.allocated(layout.size());\n"
            "      self.global_metrics.add_live(size);\n"
            "    }\n",
            "",
        ),
        (
            "    if RECORD && Self::METRICS_ENABLED {\n"
            "      self.global_metrics.sub_live(size);\n"
            "      drawers.counts.freed();\n"
            "    }\n",
            "",
        ),
    )
    for old, new in replacements:
        if out.count(old) != 1:
            raise ValueError(f"Expected one occurrence in sync/drawers.rs for {old!r}, found {out.count(old)}")
        out = out.replace(old, new)
    if re.search(r"\bMETRICS_ENABLED\b|\bglobal_metrics\b|\.\s*(?:allocated|freed)\(", out):
        raise ValueError("Residual metrics instrumentation remained after stripping sync/drawers.rs")
    return out


def parse_callgrind_ir(path: pathlib.Path) -> int:
    text = path.read_text(encoding="utf-8")
    for line in text.splitlines():
        if line.startswith("summary:"):
            parts = line.split()
            if len(parts) >= 2:
                return int(parts[1])
    raise ValueError(f"Missing Callgrind summary line in {path}")


def parse_callgrind_self_ir(path: pathlib.Path) -> dict[str, int]:
    """Sum instruction costs at each function's own lines, excluding callees."""
    functions: dict[str, int] = {}
    symbols: dict[str, str] = {}
    function = None
    ir_index = None
    position_count = 1  # Callgrind defaults to line positions.
    pending_call = False
    position = re.compile(r"(?:\*|[+-]?(?:0x[0-9a-fA-F]+|\d+))\Z")
    compressed = re.compile(r"\((\d+)\)(?:\s+(.*))?\Z")

    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if line.startswith("positions:"):
            position_count = len(line.split()) - 1
            if not position_count:
                raise ValueError("Callgrind positions are empty")
        elif line.startswith("events:"):
            events = line.split()[1:]
            if events.count("Ir") != 1:
                raise ValueError("Callgrind events do not contain exactly one Ir")
            ir_index = events.index("Ir")
        elif line.startswith(("fn=", "cfn=")):
            if pending_call:
                raise ValueError("Callgrind call is missing its cost row")
            key, name = line.split("=", 1)
            match = compressed.fullmatch(name)
            if match:
                symbol, definition = match.groups()
                if definition is not None:
                    if symbol in symbols and symbols[symbol] != definition:
                        raise ValueError("Conflicting compressed Callgrind function names")
                    symbols[symbol] = definition
                if symbol not in symbols:
                    raise ValueError("Unknown compressed Callgrind function name")
                name = symbols[symbol]
            if not name:
                raise ValueError("Empty Callgrind function name")
            if key == "fn":
                function = name
        elif line.startswith("calls="):
            if pending_call:
                raise ValueError("Callgrind call is missing its cost row")
            pending_call = True
        elif line and position.fullmatch(line.split()[0]):
            if pending_call:
                pending_call = False
                continue  # Inclusive callee cost, not this function's self cost.
            if function is None or ir_index is None:
                raise ValueError("Callgrind cost appears before function or events")
            columns = line.split()
            if len(columns) < position_count or not all(
                position.fullmatch(value) for value in columns[:position_count]
            ):
                raise ValueError("Malformed Callgrind position row")
            index = position_count + ir_index
            # Trailing event columns may be omitted when their values are zero.
            value = int(columns[index]) if index < len(columns) else 0
            if value < 0:
                raise ValueError("Negative Callgrind instruction cost")
            functions[function] = functions.get(function, 0) + value
    if ir_index is None or pending_call:
        raise ValueError("Incomplete Callgrind output")
    return functions


def print_callgrind_fn_diff(
    label: str, head_path: pathlib.Path, other_path: pathlib.Path, other: str
) -> None:
    """Print where the instructions come from. It decides nothing."""
    try:
        head = parse_callgrind_self_ir(head_path)
        before = parse_callgrind_self_ir(other_path)
        diffs = [(name, head.get(name, 0), before.get(name, 0)) for name in head.keys() | before.keys()]
        diffs = [item for item in diffs if item[1] != item[2]]
        diffs.sort(key=lambda item: (-abs(item[1] - item[2]), item[0]))
        print(f"{label}: the functions that differ most in self Ir (head - {other}):", file=sys.stderr)
        for name, ours, theirs in diffs[:15]:
            print(f"  {ours - theirs:+d} ({ours} vs {theirs}) {name}", file=sys.stderr)
        if not diffs:
            print("  No function differs", file=sys.stderr)
    except Exception as exc:
        print(f"{label}: no comparison by function: {exc}", file=sys.stderr)


@dataclasses.dataclass(frozen=True)
class Failure:
    label: str
    variant: str
    # The tree that the count was compared with, if there is one.
    other: str | None
    text: str


# Instructions by the label of a row and the name of a variant.
Counts = Mapping[tuple[str, str], int]


def counted_allocations(output: str) -> int:
    """What a bench with metrics says that they have counted."""
    found = re.search(r"(?m)^counted (\d+) allocations$", output)
    return int(found[1]) if found else 0


def ceilings(rows: Sequence[Row]) -> dict[tuple[str, str], int]:
    return {(row.label, variant): ceiling for row in rows for variant, ceiling in row.ceilings().items()}


def ceilings_of_tree(root: pathlib.Path) -> dict[tuple[str, str], int]:
    """The ceilings in the script of another tree."""
    path = root / "ci" / pathlib.Path(__file__).name
    spec = importlib.util.spec_from_file_location("parity_of_another_tree", path)
    module = importlib.util.module_from_spec(spec)
    # `dataclasses` looks a class up by its module.
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return ceilings(module.ROWS)


def decided(ours: Mapping[tuple[str, str], int], theirs: Mapping[tuple[str, str], int]) -> set[tuple[str, str]]:
    """The rows and variants that have another ceiling here than in the merge base."""
    return {key for key, ceiling in ours.items() if ceiling != theirs.get(key, ceiling)}


def judge(
    rows: Sequence[Row], head: Counts, stripped: Counts, base: Counts, counted: Mapping[str, int],
    new_ceilings: Collection[tuple[str, str]] = (),
) -> list[Failure]:
    """Every reason to fail. A count that `stripped` or `base` lacks has nothing to be compared with, and
    one of `new_ceilings` is not compared with `base`.

    `counted` has the allocations that the metrics of a row have counted. The instructions do not tell
    whether metrics are on: they can make the compiler inline less, and that can outweigh them.
    """
    failures = []
    for row in rows:
        for variant, ceiling in row.ceilings().items():
            key = (row.label, variant)
            count = head[key]

            def fail(other: str | None, text: str) -> None:
                failures.append(
                    Failure(row.label, variant, other, f"{row.label} {variant}: {count} instructions, {text}")
                )

            if count <= 0:
                fail(None, "so nothing was measured")
            if count > ceiling:
                fail(None, f"above the ceiling of {ceiling}")
            if key in stripped and count != stripped[key]:
                fail("stripped", f"{count - stripped[key]:+d} against the stripped copy")
            if key in base and key not in new_ceilings and count > base[key] * MAX_BASE_RATIO:
                fail("base", f"{count / base[key]:.6f} times the {base[key]} of the merge base")
            if variant == "detailed" and counted.get(row.label, 0) < MIN_COUNTED:
                fail(None, f"but its metrics have counted {counted.get(row.label, 0)} allocations, so they are not on")
    return failures


def check_distinct(bench: str, binaries: Sequence[pathlib.Path]) -> None:
    """Refuse to compare a binary with itself.

    Cargo names the files of a workspace member after its path inside the workspace. If the trees shared
    a target directory, the last build would overwrite the others, and every row would be equal.
    """
    if len({binary.resolve() for binary in binaries}) != len(binaries):
        raise RuntimeError(f"{bench}: two trees built the same file: {', '.join(map(str, binaries))}")


def knows(root: pathlib.Path, row: Row, variant: str) -> bool:
    """Whether the bench of an older tree has this row. Given a flag that it lacks, it would run whole."""
    bench = root / "rarena-allocator" / "benches" / f"{row.bench}.rs"
    if not bench.exists():
        return False
    source = bench.read_text(encoding="utf-8")
    return f'"{row.flag}-{variant}"' in source and f"fn {row.symbol}_{variant}(" in source


def build_bench(manifest_dir: pathlib.Path, bench_name: str) -> pathlib.Path:
    proc = subprocess.run(
        [
            "cargo",
            "bench",
            "-p",
            "rarena-allocator",
            "--bench",
            bench_name,
            "--no-run",
            "--message-format=json",
        ],
        cwd=str(manifest_dir),
        capture_output=True,
        text=True,
        check=True,
    )
    exes = []
    for line in proc.stdout.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if (
            msg.get("reason") == "compiler-artifact"
            and msg.get("executable")
            and msg.get("target", {}).get("name") == bench_name
        ):
            exes.append(pathlib.Path(msg["executable"]))
    if not exes:
        raise RuntimeError(f"{bench_name} binary not found in {manifest_dir}")
    return exes[-1]


def measure_size(bench_bin: pathlib.Path, flag: str) -> int:
    return int(subprocess.check_output([str(bench_bin), flag], text=True))


def code_size(binary: pathlib.Path) -> int:
    """The bytes of code and constants, the first column of `size`."""
    return int(subprocess.check_output(["size", str(binary)], text=True).splitlines()[1].split()[0])


def markdown(
    head: Counts, stripped: Counts, base: Counts,
    sizes: Mapping[str, tuple[int, int]], code: Mapping[str, tuple[int, int | None]],
) -> str:
    """The summary: sizes and instructions, and then the code of each bench."""
    lines = [
        "## Sizes and Callgrind `Ir`",
        "",
        "| Metric | `NoMetrics` | Uninstrumented | `DetailedMetrics` | Delta (`NoMetrics - Uninstr`) "
        "| Ceiling | Merge base (`head / base`, at most 1.02) |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for label, (ours, theirs) in sizes.items():
        lines.append(f"| `size_of::<{label}>()` (bytes) | {ours} | {theirs} | — | {ours - theirs} | — | — |")
    for row in ROWS:
        plain, detailed = (row.label, "nometrics"), (row.label, "detailed")
        if plain in stripped:
            delta = str(head[plain] - stripped[plain])
        else:
            # The thread-local row: 1,000 pairs, so 2,000 operations that look their slot up.
            per_operation = (head[plain] - head["W1[Hybrid]", "nometrics"]) / 2000
            delta = f"{per_operation:+.1f} per operation against a direct owner"
        compared = [
            f"{base[key]} ({head[key] / base[key]:.6f}x)" if key in base else "no base"
            for key in (plain, detailed) if key in head
        ]
        lines.append(
            f"| Callgrind `Ir` ({row.label}) | {head[plain]} | {stripped.get(plain, '—')} | {head.get(detailed, '—')} "
            f"| {delta} | {' / '.join(map(str, row.ceilings().values()))} | {' / '.join(compared)} |"
        )
    lines += ["", "| Code of the bench (bytes) | Head | Merge base | Ratio |", "| :--- | ---: | ---: | ---: |"]
    for bench, (ours, theirs) in code.items():
        lines.append(
            f"| {bench} | {ours} | — | — |" if theirs is None
            else f"| {bench} | {ours} | {theirs} | {ours / theirs:.4f}x |"
        )
    return "\n".join(lines) + "\n"


def run_callgrind(bench_bin: pathlib.Path, toggle_fn: str, flag: str, out_file: pathlib.Path) -> tuple[int, str]:
    """The instructions of the function, and what the bench has printed."""
    if out_file.exists():
        out_file.unlink()
    output = subprocess.run(
        [
            "valgrind",
            "--tool=callgrind",
            "--collect-atstart=no",
            f"--toggle-collect={toggle_fn}",
            f"--callgrind-out-file={out_file}",
            str(bench_bin),
            flag,
        ],
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    ).stdout
    return parse_callgrind_ir(out_file), output


def run_selftest() -> int:
    local_rs = pathlib.Path(__file__).resolve().parent.parent / "rarena-allocator/src/mem/local.rs"
    source = local_rs.read_text(encoding="utf-8")
    stripped = strip_metrics_from_local_rs(source)
    assert "_metrics: PhantomData<M>," in stripped
    assert ".metrics" not in stripped
    assert "METRICS_ENABLED" not in stripped
    assert "if outcome.tail_lifo_hit" not in stripped
    assert "if tail_lifo_hit" not in stripped
    assert "if new.size() > old.size()" not in stripped
    assert "self.backend().live_block_phys_len(" not in stripped
    assert stripped.count("#[allow(dead_code)]") == source.count("#[allow(dead_code)]")
    for freed in ("freed", "|_, _| {}"):
        assert stripped.count(
            "    let _ = if E::EPOCH_VIEW {\n"
            f"      unsafe {{ self.backend().deallocate_epoch_region(off, old, {freed}) }}\n"
            "    } else {\n"
            f"      unsafe {{ self.backend().deallocate_region(off, old, {freed}) }}\n"
            "    };\n"
        ) == 1
    assert stripped.count("    if let Some((block, _)) = in_place {\n") == 1
    assert stripped.count("let counts = self.backend().counts_mut();") == (
        source.count("let counts = self.backend().counts_mut();") - 2
    )
    for required in (
        "counts.fallback_live_allocs += 1;",
        "counts.fallback_live_allocs -= 1;",
        "counts.diagnostics.record_oom();",
        "counts.diagnostics.record_fallback();",
    ):
        assert stripped.count(required) == source.count(required) > 0

    preserved = source.replace(
        "    counts.diagnostics.record_oom();",
        "    preserved_unrelated_statement();\n    counts.diagnostics.record_oom();",
        1,
    )
    assert "preserved_unrelated_statement();" in strip_metrics_from_local_rs(preserved)

    read_start = source.index("    let prev_phys = if Self::METRICS_ENABLED {\n")
    read_end = source.index("    };\n", read_start) + len("    };\n")
    read = source[read_start:read_end]
    bad_sources = [
        source.replace(
            "counts.metrics.record_failed_alloc();",
            "counts.fallback_live_allocs += 1;\n      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "counts.metrics.record_failed_alloc();",
            "self.backend().deallocate_region(off, old);\n      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "counts.metrics.record_failed_alloc();",
            "counts.metrics.record_failed_alloc();\n      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "counts.metrics.record_failed_alloc();",
            "self.backend().leak_backing();\n      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "counts.metrics.record_failed_alloc();",
            "Tracker::record_new_metric::<usize>();\n      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "counts.metrics.record_failed_alloc();",
            "<E::Arena as Backend>::live_block_phys_len(self.backend(), off, old);\n"
            "      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "self.backend().live_block_phys_len(off, old)",
            "self.backend().live_block_phys_len(addr, old)",
            1,
        ),
        source.replace(read, read.replace("      unsafe {", "      surprise();\n      unsafe {"), 1),
        source.replace(read, "", 1).replace("    counts.diagnostics.record_oom();", read + "    counts.diagnostics.record_oom();", 1),
        source.replace(
            "      counts.metrics.record_failed_alloc();\n    }",
            "      counts.metrics.record_failed_alloc();",
            1,
        ),
        source.replace(
            "      counts.metrics.record_failed_alloc();\n    }",
            "      counts.metrics.record_failed_alloc();\n    }\n    else { unexpected(); }",
            1,
        ),
        source + "\nunexpected.record_new_metric();\n",
        source + "\nTracker::record_new_metric();\n",
        source + "\nTracker::record_new_metric::<usize>();\n",
        source + "\nDiagnostics::record_oom();\n",
        source + "\n<E::Arena as Backend>::live_block_phys_len(self.backend(), off, old);\n",
        source + "\nif Self::METRICS_ENABLED {\n  counts.metrics.record_failed_alloc();\n}\n",
    ]
    for bad_source in bad_sources:
        assert bad_source != source
        try:
            strip_metrics_from_local_rs(bad_source)
        except ValueError:
            pass
        else:
            raise AssertionError("stripper accepted unexpected or malformed instrumentation")

    sample = "# callgrind format\nevents: Ir\nsummary: 1234567\n"
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "cg.out"
        p.write_text(sample, encoding="utf-8")
        assert parse_callgrind_ir(p) == 1234567

        nm = pathlib.Path(td) / "nm.out"
        un = pathlib.Path(td) / "un.out"
        nm.write_text(
            "positions: instr line\nevents: Dr Ir\n"
            "fn=(1) alpha\n0x100 1 1 100\ncfn=(2) beta\ncalls=1 0x200 10\n"
            "+1 +1 10 999\n+2 * 1 10\nfn=(2)\n0x200 10 2 30\n"
            "fn=(1)\n* +1 3 20\n",
            encoding="utf-8",
        )
        un.write_text(
            "events: Ir\nfn=(1) alpha\n1 50\ncfn=(2) beta\ncalls=1 4\n"
            "+1 900\nfn=(2)\n4 40\nfn=(3) gamma\n1 15\n",
            encoding="utf-8",
        )
        assert parse_callgrind_self_ir(nm) == {"alpha": 130, "beta": 30}
        assert parse_callgrind_self_ir(un) == {"alpha": 50, "beta": 40, "gamma": 15}
        import contextlib
        import io

        output = io.StringIO()
        with contextlib.redirect_stderr(output):
            print_callgrind_fn_diff("W4", nm, un, "base")
        lines = output.getvalue().splitlines()
        assert len(lines) == 4
        assert "+80 (130 vs 50) alpha" in lines[1]
        assert "-15 (0 vs 15) gamma" in lines[2]
        assert "-10 (30 vs 40) beta" in lines[3]

        nm.write_text(
            "events: Ir\n" + "".join(f"fn=rank{i:02}\n1 {i + 1}\n" for i in range(16)),
            encoding="utf-8",
        )
        un.write_text("events: Ir\nfn=empty\n1 0\n", encoding="utf-8")
        output = io.StringIO()
        with contextlib.redirect_stderr(output):
            print_callgrind_fn_diff("W5", nm, un, "base")
        lines = output.getvalue().splitlines()
        assert len(lines) == 16 and lines[1].endswith("rank15")
        assert all(not line.endswith("rank00") for line in lines)

        nm.write_text("events: Dr\n", encoding="utf-8")
        output = io.StringIO()
        with contextlib.redirect_stderr(output):
            print_callgrind_fn_diff("W3", nm, un, "base")
        assert "W3: no comparison by function:" in output.getvalue()

    inner = (local_rs.parent / "local/inner.rs").read_text(encoding="utf-8")
    assert strip_metrics_from_inner_rs(inner).count("      metrics: None,\n") == 2
    for bad_inner in (
        inner.replace("      metrics: self.counts.metrics.snapshot(),\n", "", 1),
        inner + "\nself.counts.metrics.record_failed_alloc();\n",
        inner + "\nTracker::record_new_metric();\n",
        inner + "\nself.live_block_phys_len(addr, old);\n",
    ):
        assert bad_inner != inner
        try:
            strip_metrics_from_inner_rs(bad_inner)
        except ValueError:
            pass
        else:
            raise AssertionError("stripper accepted unexpected instrumentation in local/inner.rs")

    print("check_nometrics_parity.py selftest (local.rs): OK")

    sync_rs = pathlib.Path(__file__).resolve().parent.parent / "rarena-allocator/src/mem/sync.rs"
    sync_src = sync_rs.read_text(encoding="utf-8")
    sync_stripped = strip_metrics_from_sync_rs(sync_src)
    assert "_metrics: PhantomData<M>," in sync_stripped
    assert "_global_metrics: PhantomData<C::Metrics>," in sync_stripped
    assert "METRICS_ENABLED" not in sync_stripped
    bad_sync = sync_src.replace(
        "self.global_metrics.record_global_failed_alloc();",
        "self.diagnostics.record_oom();\n      self.global_metrics.record_global_failed_alloc();",
        1,
    )
    try:
        strip_metrics_from_sync_rs(bad_sync)
    except ValueError:
        pass
    else:
        raise AssertionError("sync stripper accepted unrelated statement inside metrics guard")

    drawers = (sync_rs.parent / "sync/drawers.rs").read_text(encoding="utf-8")
    assert "METRICS_ENABLED" in drawers and "METRICS_ENABLED" not in strip_metrics_from_sync_drawers_rs(drawers)
    for bad_drawers in (
        drawers.replace("      self.global_metrics.add_live(size);\n", "", 1),
        drawers + "\nself.global_metrics.add_live(size);\n",
    ):
        assert bad_drawers != drawers
        try:
            strip_metrics_from_sync_drawers_rs(bad_drawers)
        except ValueError:
            pass
        else:
            raise AssertionError("stripper accepted unexpected instrumentation in sync/drawers.rs")

    run_judge_selftest(local_rs.parents[3])
    print("check_nometrics_parity.py selftest: OK")
    return 0


def run_judge_selftest(repo_root: pathlib.Path) -> None:
    for row in ROWS:
        for variant in row.ceilings():
            assert knows(repo_root, row, variant), f"{row.bench} has no {row.label} {variant}"
    assert not knows(repo_root, dataclasses.replace(ROWS[0], bench="w9_missing"), "nometrics")
    assert not knows(repo_root, dataclasses.replace(ROWS[0], flag="--callgrind-missing"), "nometrics")

    # Every count 3% below its ceiling, so that the merge base decides and not the ceiling.
    head = {
        (row.label, variant): ceiling * 97 // 100
        for row in ROWS for variant, ceiling in row.ceilings().items()
    }
    stripped = {
        (row.label, "nometrics"): head[row.label, "nometrics"]
        for row in ROWS if row.ceiling_detailed is not None
    }

    everything = {row.label: MIN_COUNTED for row in ROWS}

    def failures(
        changes: Counts = {}, *, stripped: Counts = stripped, base: Counts = head,
        counted: Mapping[str, int] = everything, new_ceilings: Collection[tuple[str, str]] = (),
    ) -> list[tuple[str, str, str | None]]:
        found = judge(ROWS, {**head, **changes}, stripped, base, counted, new_ceilings)
        return [(failure.label, failure.variant, failure.other) for failure in found]

    assert failures() == []
    assert failures(base={}) == []

    hybrid = ("W1[Hybrid]", "nometrics")
    slower = {hybrid: head[hybrid] * 1021 // 1000}
    assert slower[hybrid] < ceilings(ROWS)[hybrid]
    assert failures(slower, stripped=stripped | slower) == [(*hybrid, "base")]
    # Unless it has a new ceiling. That says nothing about the other rows, or about the ceiling itself.
    ours = ceilings_of_tree(repo_root)
    assert ours == ceilings(ROWS) and decided(ours, ours) == set() == decided(ours, {})
    for other in (ours[hybrid] - 1, ours[hybrid] + 1):
        assert decided(ours, ours | {hybrid: other}) == {hybrid}
    assert failures(slower, stripped=stripped | slower, new_ceilings={hybrid}) == []
    above = {hybrid: ours[hybrid] + 1}
    assert failures(above, stripped=stripped | above, new_ceilings={hybrid}) == [(*hybrid, None)]
    # Equal without metrics, and 5% dearer with them.
    slab = ("W1[Freelist]", "detailed")
    assert failures(base=head | {slab: head[slab] * 100 // 105}) == [(*slab, "base")]
    # A merge base that is just as high does not help a row above its ceiling.
    shared = ("W6[SyncHybrid 1T]", "nometrics")
    high = {shared: ROWS[-1].ceiling + 1}
    assert failures(high, stripped=stripped | high, base=head | high) == [(*shared, None)]
    assert failures({hybrid: head[hybrid] + 1}) == [(*hybrid, "stripped")]
    # Metrics may cost nothing, but they have to count.
    assert failures({slab: head["W1[Freelist]", "nometrics"]}) == []
    assert failures(counted=everything | {slab[0]: 1}) == [(*slab, None)]
    assert counted_allocations("W1\ncounted 2001 allocations\n") == 2001
    assert counted_allocations("counted no allocations\n") == 0
    assert (*hybrid, None) in failures({hybrid: 0})

    sizes = {label: (8, 8) for label, _, _ in SIZES}
    table = markdown(head, stripped, head, sizes, {"w1_slab": (10, 8), "w2_churn": (10, None)})
    assert table.count("(1.000000x)") == len(head) and "no base" not in table
    assert "| w1_slab | 10 | 8 | 1.2500x |" in table and "| w2_churn | 10 | — | — |" in table
    assert markdown(head, stripped, {}, sizes, {}).count("no base") == len(head)

    check_distinct("w1_slab", [pathlib.Path("a/w1"), pathlib.Path("b/w1")])
    try:
        check_distinct("w1_slab", [pathlib.Path("a/w1"), pathlib.Path("b/w1"), pathlib.Path("a/../a/w1")])
    except RuntimeError:
        pass
    else:
        raise AssertionError("one file was accepted for two trees")


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Count the instructions of W1 to W6, and judge them")
    ap.add_argument("--selftest", action="store_true", help="Run offline selftests")
    ap.add_argument("--repo-root", default=".", help="Workspace root directory")
    ap.add_argument("--base-dir", help="Optional checkout of the merge base to compare with")
    ap.add_argument("--work-dir", help="Temporary directory for the stripped copy and the outputs")
    ap.add_argument("--summary-out", help="Optional Markdown file to append summary table to")
    args = ap.parse_args(argv)

    if args.selftest:
        return run_selftest()

    if not args.work_dir:
        ap.error("--work-dir is required unless --selftest is set")

    repo_root = pathlib.Path(args.repo_root).resolve()
    work_dir = pathlib.Path(args.work_dir).resolve()
    if work_dir.exists():
        shutil.rmtree(work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)

    uninstr_dir = work_dir / "uninstrumented"
    shutil.copytree(
        repo_root,
        uninstr_dir,
        ignore=shutil.ignore_patterns(".git", "target", "wip"),
    )
    for name, strip in (
        ("local.rs", strip_metrics_from_local_rs),
        ("local/inner.rs", strip_metrics_from_inner_rs),
        ("sync.rs", strip_metrics_from_sync_rs),
        ("sync/drawers.rs", strip_metrics_from_sync_drawers_rs),
    ):
        path = uninstr_dir / "rarena-allocator" / "src" / "mem" / name
        path.write_text(strip(path.read_text(encoding="utf-8")), encoding="utf-8")

    trees = {"head": repo_root, "stripped": uninstr_dir}
    if args.base_dir:
        trees["base"] = pathlib.Path(args.base_dir).resolve()

    # Each tree builds into its own `target`: see `check_distinct`.
    binaries: dict[tuple[str, str], pathlib.Path] = {}
    for bench in dict.fromkeys(row.bench for row in ROWS):
        for tree, root in trees.items():
            if (root / "rarena-allocator" / "benches" / f"{bench}.rs").exists():
                binaries[tree, bench] = build_bench(root, bench)
        check_distinct(bench, [path for (_, name), path in binaries.items() if name == bench])

    sizes = {
        label: (measure_size(binaries["head", bench], flag), measure_size(binaries["stripped", bench], flag))
        for label, bench, flag in SIZES
    }
    code = {
        bench: (code_size(path), code_size(binaries["base", bench]) if ("base", bench) in binaries else None)
        for (tree, bench), path in binaries.items() if tree == "head"
    }

    def out_file(tree: str, row: Row, variant: str) -> pathlib.Path:
        return work_dir / f"cg.{row.symbol}{row.flag}.{variant}.{tree}.out"

    counts: dict[str, dict[tuple[str, str], int]] = {"head": {}, "stripped": {}, "base": {}}
    counted: dict[str, int] = {}
    for row in ROWS:
        for variant in row.ceilings():
            measured = ["head"]
            if variant == "nometrics" and row.ceiling_detailed is not None:
                measured.append("stripped")
            if "base" in trees and knows(trees["base"], row, variant):
                measured.append("base")
            for tree in measured:
                counts[tree][row.label, variant], output = run_callgrind(
                    binaries[tree, row.bench],
                    f"{row.symbol}_{variant}",
                    f"{row.flag}-{variant}",
                    out_file(tree, row, variant),
                )
                if (tree, variant) == ("head", "detailed"):
                    counted[row.label] = counted_allocations(output)

    table = markdown(counts["head"], counts["stripped"], counts["base"], sizes, code)
    print(table)
    if args.summary_out:
        with open(args.summary_out, "a", encoding="utf-8") as f:
            f.write(table)

    errors = [
        f"{label}: metrics that are off change its size by {ours - theirs} bytes"
        for label, (ours, theirs) in sizes.items() if ours != theirs
    ]
    rows = {row.label: row for row in ROWS}
    new_ceilings = decided(ceilings(ROWS), ceilings_of_tree(trees["base"])) if "base" in trees else set()
    for label, variant in sorted(new_ceilings):
        print(f"{label} {variant}: it has a new ceiling, so the merge base does not judge it")
    for failure in judge(ROWS, counts["head"], counts["stripped"], counts["base"], counted, new_ceilings):
        errors.append(failure.text)
        if failure.other:
            row = rows[failure.label]
            print_callgrind_fn_diff(
                f"{failure.label} {failure.variant}",
                out_file("head", row, failure.variant),
                out_file(failure.other, row, failure.variant),
                failure.other,
            )
    for error in errors:
        print(f"ERROR: {error}", file=sys.stderr)
    if errors:
        return 1
    print("check_nometrics_parity.py: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
