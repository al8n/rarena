#!/usr/bin/env python3
"""Verify 0-byte and 0-instruction Callgrind Ir parity for NoMetrics (Revision 8 §7.2).

Compiles the real workspace benchmarks alongside a genuinely uninstrumented copy
(with the `Accounting::metrics` field and complete metrics guards removed from
`local.rs`) in a temporary directory, then compares arena sizes and Callgrind
`Ir` for W1, W2, W3, W4 and W5 against the uninstrumented and detailed variants.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
from typing import Sequence


EXPECTED_METRICS_GUARDS = (
    ("record_failed_alloc",),
    ("record_region_alloc",),
    ("record_fallback_alloc",),
    ("record_fallback_dealloc",),
    ("record_region_dealloc", "record_tail_lifo_hit"),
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
    counts.metrics.record_region_dealloc(prev_phys);
    if tail_lifo_hit { counts.metrics.record_tail_lifo_hit(); }
    """,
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
    if fallback {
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
    snapshot = "      metrics: self.counts.metrics.snapshot(),\n"
    if out.count(snapshot) != 7:
        raise ValueError("Expected exactly seven metrics snapshots")
    out = out.replace(snapshot, "      metrics: None,\n")

    # Remove the three metrics-only reads only in their expected methods,
    # immediately before the corresponding backend operation.
    read_pattern = re.compile(
        r"(?m)^    let prev_phys = if Self::METRICS_ENABLED \{\n"
        r"      // SAFETY: [^\n]+\n"
        r"      unsafe \{ self\.backend\(\)\.live_block_phys_len\((off|addr), old\) \}\n"
        r"    \} else \{\n      0\n    \};\n"
    )
    reads = list(read_pattern.finditer(out))
    dealloc_action = (
        "    let tail_lifo_hit = if E::EPOCH_VIEW {\n"
        "      unsafe { self.backend().deallocate_epoch_region(off, old) }\n"
        "    } else {\n"
        "      unsafe { self.backend().deallocate_region(off, old) }\n"
        "    };\n"
    )
    resize_action = (
        "    let in_place = if E::EPOCH_VIEW {\n"
        "      unsafe { self.backend().resize_in_place_epoch(addr, old, new, kind) }\n"
        "    } else {\n"
        "      unsafe { self.backend().resize_in_place(addr, old, new, kind) }\n"
        "    };\n"
    )
    actions = (dealloc_action, resize_action, dealloc_action)
    functions = (
        "  unsafe fn deallocate(&mut self, ptr: NonNull<u8>, old: Layout) {\n",
        "  unsafe fn resize(\n",
        "  unsafe fn relocate(\n",
    )
    if len(reads) != 3 or [m.group(1) for m in reads] != ["off", "addr", "off"]:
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
    if out.count(dealloc_action) != 2:
        raise ValueError("Expected two region deallocation results")
    out = out.replace(
        dealloc_action,
        dealloc_action.replace("let tail_lifo_hit =", "let _ =", 1),
    )
    in_place_bind = "    if let Some((block, tail_lifo_hit)) = in_place {\n"
    if out.count(in_place_bind) != 1:
        raise ValueError("Expected one in-place resize binding")
    out = out.replace(in_place_bind, "    if let Some((block, _)) = in_place {\n", 1)

    if re.search(r"\.\s*metrics\b|\bMETRICS_ENABLED\b|\btracks_metrics\b|\bprev_phys\b|\btail_lifo_hit\b", out):
        raise ValueError("Residual metrics instrumentation remained after stripping local.rs")
    # Keep the backend declaration and 7 implementations intact, but reject any
    # additional reads, including fully-qualified calls.
    if (
        len(re.findall(r"\blive_block_phys_len\b", out)) != 8
        or len(re.findall(r"(?m)^  unsafe fn live_block_phys_len\(", out)) != 8
    ):
        raise ValueError("Residual or unexpected metrics-only reference: live_block_phys_len")
    records = set(re.findall(r"\b(record_[a-zA-Z0-9_]+)\b", out))
    diagnostics = {"record_fallback", "record_hugepage_fallback", "record_oom", "record_purge"}
    if records - diagnostics or re.search(r"::\s*record_[a-zA-Z0-9_]+\b", out):
        raise ValueError(f"Unexpected recording calls remained: {sorted(records - diagnostics)}")
    return out


def strip_metrics_from_sync_rs(source: str) -> str:
    """Produce a genuinely uninstrumented sync.rs with zero MetricsTracker fields or calls."""
    out = source
    replacements = [
        ("  metrics: M,\n", "  _metrics: PhantomData<M>,\n", 1),
        ("        metrics: M::default(),\n", "        _metrics: PhantomData,\n", 1),
        (
            "  global_metrics: <<A::Metrics as MetricsPolicy>::Storage as MetricsTracker>::GlobalSync,\n",
            "  _global_metrics: PhantomData<A::Metrics>,\n",
            1,
        ),
        (
            "      global_metrics: <<<A::Metrics as MetricsPolicy>::Storage as MetricsTracker>::GlobalSync>::new(\n      ),\n",
            "      _global_metrics: PhantomData,\n",
            1,
        ),
        (
            "  const METRICS_ENABLED: bool = <A::Metrics as MetricsPolicy>::ENABLED;\n",
            "",
            1,
        ),
        (
            "    let is_realloc = Self::METRICS_ENABLED && (raw_off & REMOTE_REALLOC_FLAG) != 0;\n"
            "    let off = if Self::METRICS_ENABLED {\n"
            "      raw_off & !REMOTE_REALLOC_FLAG\n"
            "    } else {\n"
            "      raw_off\n"
            "    };\n",
            "    let off = raw_off;\n",
            1,
        ),
        (
            "    let prev_phys = match entry.decode(g) {\n",
            "    let _ = match entry.decode(g) {\n",
            1,
        ),
        (
            "            let prev_phys = unsafe {\n",
            "            let _ = unsafe {\n",
            2,
        ),
        (
            "            let tail_lifo_hit = match unsafe { inner.engine.try_dealloc_epoch_active(addr, old) } {\n",
            "            let _ = match unsafe { inner.engine.try_dealloc_epoch_active(addr, old) } {\n",
            1,
        ),
        (
            "        if let Some((block, tail_lifo_hit)) = in_place {\n",
            "        if let Some((block, _)) = in_place {\n",
            1,
        ),
        (
            "        let (prev_phys, tail_lifo_hit) = match owner {\n",
            "        let (_, _) = match owner {\n",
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
            "        if let Some((block, prev_bytes)) = in_place {\n",
            "        if let Some((block, _)) = in_place {\n",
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
    ]
    for old, new, expected_count in replacements:
        if out.count(old) != expected_count:
            raise ValueError(
                f"Expected {expected_count} occurrences in sync.rs for {old!r}, found {out.count(old)}"
            )
        out = out.replace(old, new)

    # Remove metrics-only prev_phys read in resize_impl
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
        r"(?m)^      if Self::METRICS_ENABLED\n"
        r"        && let \(Some\(acc\), Some\(snap\)\) = \(shard_metrics\.as_mut\(\), inner\.metrics\.snapshot\(\)\)\n"
        r"      \{\n"
        r"(?:        [^\n]*\n)+"
        r"      \}\n"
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
    if n_guards != 30:
        raise ValueError(f"Expected 30 metrics guards in sync.rs, removed {n_guards}")

    cell_start = out.index("impl<A: SyncArenaBackend> SyncCell<A> {")
    cell_tail = out[cell_start:]
    if re.search(r"\bMETRICS_ENABLED\b|\bglobal_metrics\b|inner\.metrics\b", cell_tail):
        raise ValueError("Residual metrics instrumentation remained in SyncCell after stripping sync.rs")

    for required in (
        "diagnostics",
        "fallback_live_allocs",
        "huge_live_allocs",
        "dealloc_slab",
        "dealloc_tlsf",
        "alloc_epoch",
        "Global.",
    ):
        if out.count(required) != source.count(required):
            raise ValueError(f"Metrics stripping altered required sync.rs symbol count: {required}")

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


def print_callgrind_fn_diff(label: str, nm_path: pathlib.Path, un_path: pathlib.Path) -> None:
    """Print a best-effort diagnostic without changing the parity gate."""
    try:
        nm = parse_callgrind_self_ir(nm_path)
        un = parse_callgrind_self_ir(un_path)
        diffs = [(name, nm.get(name, 0), un.get(name, 0)) for name in nm.keys() | un.keys()]
        diffs = [item for item in diffs if item[1] != item[2]]
        diffs.sort(key=lambda item: (-abs(item[1] - item[2]), item[0]))
        print(f"{label} top 15 differing functions by self Ir (NoMetrics - Uninstrumented):", file=sys.stderr)
        for name, real, stripped in diffs[:15]:
            print(f"  {real - stripped:+d} ({real} vs {stripped}) {name}", file=sys.stderr)
        if not diffs:
            print("  No differing function costs found", file=sys.stderr)
    except Exception as exc:
        print(f"{label} function self Ir diagnostic unavailable: {exc}", file=sys.stderr)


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


def measure_size(bench_bin: pathlib.Path, flag: str = "--print-nometrics-size") -> int:
    out = subprocess.check_output([str(bench_bin), flag], text=True).strip()
    return int(out)


def run_callgrind(bench_bin: pathlib.Path, toggle_fn: str, flag: str, out_file: pathlib.Path) -> int:
    if out_file.exists():
        out_file.unlink()
    subprocess.run(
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
    )
    return parse_callgrind_ir(out_file)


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
    assert stripped.count(
        "    let _ = if E::EPOCH_VIEW {\n"
        "      unsafe { self.backend().deallocate_epoch_region(off, old) }\n"
        "    } else {\n"
        "      unsafe { self.backend().deallocate_region(off, old) }\n"
        "    };\n"
    ) == 2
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
            print_callgrind_fn_diff("W4", nm, un)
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
            print_callgrind_fn_diff("W5", nm, un)
        lines = output.getvalue().splitlines()
        assert len(lines) == 16 and lines[1].endswith("rank15")
        assert all(not line.endswith("rank00") for line in lines)

        nm.write_text("events: Dr\n", encoding="utf-8")
        output = io.StringIO()
        with contextlib.redirect_stderr(output):
            print_callgrind_fn_diff("W3", nm, un)
        assert "W3 function self Ir diagnostic unavailable:" in output.getvalue()

    print("check_nometrics_parity.py selftest (local.rs): OK")

    sync_rs = pathlib.Path(__file__).resolve().parent.parent / "rarena-allocator/src/mem/sync.rs"
    sync_src = sync_rs.read_text(encoding="utf-8")
    sync_stripped = strip_metrics_from_sync_rs(sync_src)
    assert "_metrics: PhantomData<M>," in sync_stripped
    assert "_global_metrics: PhantomData<A::Metrics>," in sync_stripped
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

    print("check_nometrics_parity.py selftest: OK")
    return 0


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Check 0-byte and 0-Ir NoMetrics parity")
    ap.add_argument("--selftest", action="store_true", help="Run offline selftests")
    ap.add_argument("--repo-root", default=".", help="Workspace root directory")
    ap.add_argument("--base-dir", help="Optional merge-base checkout directory for W1-W5 Ir regression checks (<= 1.02)")
    ap.add_argument("--work-dir", help="Temporary directory for uninstrumented build and outputs")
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
    uninstr_local = uninstr_dir / "rarena-allocator" / "src" / "mem" / "local.rs"
    uninstr_local.write_text(
        strip_metrics_from_local_rs(uninstr_local.read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    uninstr_sync = uninstr_dir / "rarena-allocator" / "src" / "mem" / "sync.rs"
    uninstr_sync.write_text(
        strip_metrics_from_sync_rs(uninstr_sync.read_text(encoding="utf-8")),
        encoding="utf-8",
    )

    real_w1 = build_bench(repo_root, "w1_slab")
    uninstr_w1 = build_bench(uninstr_dir, "w1_slab")
    real_w2 = build_bench(repo_root, "w2_churn")
    uninstr_w2 = build_bench(uninstr_dir, "w2_churn")
    real_w3 = build_bench(repo_root, "w3_epoch")
    uninstr_w3 = build_bench(uninstr_dir, "w3_epoch")
    real_w4 = build_bench(repo_root, "w4_tlsf")
    uninstr_w4 = build_bench(uninstr_dir, "w4_tlsf")
    real_w5 = build_bench(repo_root, "w5_overaligned")
    uninstr_w5 = build_bench(uninstr_dir, "w5_overaligned")
    real_w6 = build_bench(repo_root, "w6_concurrent")
    uninstr_w6 = build_bench(uninstr_dir, "w6_concurrent")

    w1_fl_size_real = measure_size(real_w1, "--print-nometrics-size")
    w1_fl_size_uninstr = measure_size(uninstr_w1, "--print-nometrics-size")
    w1_fl_size_delta = w1_fl_size_real - w1_fl_size_uninstr

    w1_bm_size_real = measure_size(real_w1, "--print-bitmap-nometrics-size")
    w1_bm_size_uninstr = measure_size(uninstr_w1, "--print-bitmap-nometrics-size")
    w1_bm_size_delta = w1_bm_size_real - w1_bm_size_uninstr

    w1_hyb_size_real = measure_size(real_w1, "--print-hybrid-nometrics-size")
    w1_hyb_size_uninstr = measure_size(uninstr_w1, "--print-hybrid-nometrics-size")
    w1_hyb_size_delta = w1_hyb_size_real - w1_hyb_size_uninstr

    w3_size_real = measure_size(real_w3)
    w3_size_uninstr = measure_size(uninstr_w3)
    w3_size_delta = w3_size_real - w3_size_uninstr

    w4_size_real = measure_size(real_w4)
    w4_size_uninstr = measure_size(uninstr_w4)
    w4_size_delta = w4_size_real - w4_size_uninstr

    w6_size_real = measure_size(real_w6)
    w6_size_uninstr = measure_size(uninstr_w6)
    w6_size_delta = w6_size_real - w6_size_uninstr

    w1_fl_ir_nm = run_callgrind(
        real_w1, "rarena_w1_freelist_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w1fl.nm.out"
    )
    w1_fl_ir_un = run_callgrind(
        uninstr_w1, "rarena_w1_freelist_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w1fl.un.out"
    )
    w1_fl_ir_det = run_callgrind(
        real_w1, "rarena_w1_freelist_hot_detailed", "--callgrind-detailed", work_dir / "cg.w1fl.det.out"
    )
    w1_fl_ir_delta = w1_fl_ir_nm - w1_fl_ir_un

    w1_bm_ir_nm = run_callgrind(
        real_w1, "rarena_w1_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", work_dir / "cg.w1bm.nm.out"
    )
    w1_bm_ir_un = run_callgrind(
        uninstr_w1, "rarena_w1_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", work_dir / "cg.w1bm.un.out"
    )
    w1_bm_ir_det = run_callgrind(
        real_w1, "rarena_w1_bitmap_hot_detailed", "--callgrind-bitmap-detailed", work_dir / "cg.w1bm.det.out"
    )
    w1_bm_ir_delta = w1_bm_ir_nm - w1_bm_ir_un

    w1_hyb_ir_nm = run_callgrind(
        real_w1, "rarena_w1_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w1hyb.nm.out"
    )
    w1_hyb_ir_un = run_callgrind(
        uninstr_w1, "rarena_w1_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w1hyb.un.out"
    )
    w1_hyb_ir_det = run_callgrind(
        real_w1, "rarena_w1_hybrid_hot_detailed", "--callgrind-hybrid-detailed", work_dir / "cg.w1hyb.det.out"
    )
    w1_hyb_ir_delta = w1_hyb_ir_nm - w1_hyb_ir_un

    # The same trace through a thread-local handle: 1,000 pairs, so 2,000 slot lookups.
    w1_tls_ir_nm = run_callgrind(
        real_w1, "rarena_w1_tls_hybrid_hot_nometrics", "--callgrind-tls-nometrics", work_dir / "cg.w1tls.nm.out"
    )
    w1_tls_ir_per_op = (w1_tls_ir_nm - w1_hyb_ir_nm) / 2000

    w2_fl_ir_nm = run_callgrind(
        real_w2, "rarena_w2_freelist_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w2fl.nm.out"
    )
    w2_fl_ir_un = run_callgrind(
        uninstr_w2, "rarena_w2_freelist_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w2fl.un.out"
    )
    w2_fl_ir_det = run_callgrind(
        real_w2, "rarena_w2_freelist_hot_detailed", "--callgrind-detailed", work_dir / "cg.w2fl.det.out"
    )
    w2_fl_ir_delta = w2_fl_ir_nm - w2_fl_ir_un

    w2_bm_ir_nm = run_callgrind(
        real_w2, "rarena_w2_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", work_dir / "cg.w2bm.nm.out"
    )
    w2_bm_ir_un = run_callgrind(
        uninstr_w2, "rarena_w2_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", work_dir / "cg.w2bm.un.out"
    )
    w2_bm_ir_det = run_callgrind(
        real_w2, "rarena_w2_bitmap_hot_detailed", "--callgrind-bitmap-detailed", work_dir / "cg.w2bm.det.out"
    )
    w2_bm_ir_delta = w2_bm_ir_nm - w2_bm_ir_un

    w2_hyb_ir_nm = run_callgrind(
        real_w2, "rarena_w2_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w2hyb.nm.out"
    )
    w2_hyb_ir_un = run_callgrind(
        uninstr_w2, "rarena_w2_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w2hyb.un.out"
    )
    w2_hyb_ir_det = run_callgrind(
        real_w2, "rarena_w2_hybrid_hot_detailed", "--callgrind-hybrid-detailed", work_dir / "cg.w2hyb.det.out"
    )
    w2_hyb_ir_delta = w2_hyb_ir_nm - w2_hyb_ir_un

    w3_ir_nm = run_callgrind(
        real_w3, "rarena_w3_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w3.nm.out"
    )
    w3_ir_un = run_callgrind(
        uninstr_w3, "rarena_w3_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w3.un.out"
    )
    w3_ir_det = run_callgrind(
        real_w3, "rarena_w3_hot_detailed", "--callgrind-detailed", work_dir / "cg.w3.det.out"
    )
    w3_ir_delta = w3_ir_nm - w3_ir_un

    w3_hyb_ir_nm = run_callgrind(
        real_w3, "rarena_w3_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w3hyb.nm.out"
    )
    w3_hyb_ir_un = run_callgrind(
        uninstr_w3, "rarena_w3_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w3hyb.un.out"
    )
    w3_hyb_ir_det = run_callgrind(
        real_w3, "rarena_w3_hybrid_hot_detailed", "--callgrind-hybrid-detailed", work_dir / "cg.w3hyb.det.out"
    )
    w3_hyb_ir_delta = w3_hyb_ir_nm - w3_hyb_ir_un

    w4_ir_nm = run_callgrind(
        real_w4, "rarena_w4_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w4.nm.out"
    )
    w4_ir_un = run_callgrind(
        uninstr_w4, "rarena_w4_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w4.un.out"
    )
    w4_ir_det = run_callgrind(
        real_w4, "rarena_w4_hot_detailed", "--callgrind-detailed", work_dir / "cg.w4.det.out"
    )
    w4_ir_delta = w4_ir_nm - w4_ir_un

    w4_hyb_ir_nm = run_callgrind(
        real_w4, "rarena_w4_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w4hyb.nm.out"
    )
    w4_hyb_ir_un = run_callgrind(
        uninstr_w4, "rarena_w4_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w4hyb.un.out"
    )
    w4_hyb_ir_det = run_callgrind(
        real_w4, "rarena_w4_hybrid_hot_detailed", "--callgrind-hybrid-detailed", work_dir / "cg.w4hyb.det.out"
    )
    w4_hyb_ir_delta = w4_hyb_ir_nm - w4_hyb_ir_un

    w5_ir_nm = run_callgrind(
        real_w5, "rarena_w5_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w5.nm.out"
    )
    w5_ir_un = run_callgrind(
        uninstr_w5, "rarena_w5_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w5.un.out"
    )
    w5_ir_det = run_callgrind(
        real_w5, "rarena_w5_hot_detailed", "--callgrind-detailed", work_dir / "cg.w5.det.out"
    )
    w5_ir_delta = w5_ir_nm - w5_ir_un

    w5_hyb_ir_nm = run_callgrind(
        real_w5, "rarena_w5_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w5hyb.nm.out"
    )
    w5_hyb_ir_un = run_callgrind(
        uninstr_w5, "rarena_w5_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", work_dir / "cg.w5hyb.un.out"
    )
    w5_hyb_ir_det = run_callgrind(
        real_w5, "rarena_w5_hybrid_hot_detailed", "--callgrind-hybrid-detailed", work_dir / "cg.w5hyb.det.out"
    )
    w5_hyb_ir_delta = w5_hyb_ir_nm - w5_hyb_ir_un

    w6_sync_ir_nm = run_callgrind(
        real_w6, "rarena_w6_sync_hybrid_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w6sync.nm.out"
    )
    w6_sync_ir_un = run_callgrind(
        uninstr_w6, "rarena_w6_sync_hybrid_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w6sync.un.out"
    )
    w6_sync_ir_det = run_callgrind(
        real_w6, "rarena_w6_sync_hybrid_hot_detailed", "--callgrind-detailed", work_dir / "cg.w6sync.det.out"
    )
    w6_sync_ir_delta = w6_sync_ir_nm - w6_sync_ir_un

    rows = [
        "## NoMetrics Callgrind `Ir` & `size_of` Parity",
        "",
        "| Metric | `NoMetrics` | Uninstrumented | `DetailedMetrics` | Delta (`NoMetrics - Uninstr`) |",
        "| :--- | ---: | ---: | ---: | ---: |",
        f"| `size_of::<LocalSlabArena[Freelist]>()` (bytes) | {w1_fl_size_real} | {w1_fl_size_uninstr} | — | {w1_fl_size_delta} |",
        f"| `size_of::<LocalSlabArena[Bitmap]>()` (bytes) | {w1_bm_size_real} | {w1_bm_size_uninstr} | — | {w1_bm_size_delta} |",
        f"| `size_of::<LocalHybridArena>()` (bytes) | {w1_hyb_size_real} | {w1_hyb_size_uninstr} | — | {w1_hyb_size_delta} |",
        f"| `size_of::<LocalEpochArena>()` (bytes) | {w3_size_real} | {w3_size_uninstr} | — | {w3_size_delta} |",
        f"| `size_of::<LocalTlsfArena>()` (bytes) | {w4_size_real} | {w4_size_uninstr} | — | {w4_size_delta} |",
        f"| `size_of::<SyncHybridArena>()` (bytes) | {w6_size_real} | {w6_size_uninstr} | — | {w6_size_delta} |",
        f"| Callgrind `Ir` (W1 Slab Freelist 1k LIFO) | {w1_fl_ir_nm} | {w1_fl_ir_un} | {w1_fl_ir_det} | {w1_fl_ir_delta} |",
        f"| Callgrind `Ir` (W1 Slab Bitmap 1k LIFO) | {w1_bm_ir_nm} | {w1_bm_ir_un} | {w1_bm_ir_det} | {w1_bm_ir_delta} |",
        f"| Callgrind `Ir` (W1 Hybrid 1k LIFO) | {w1_hyb_ir_nm} | {w1_hyb_ir_un} | {w1_hyb_ir_det} | {w1_hyb_ir_delta} |",
        f"| Callgrind `Ir` (W1 Hybrid 1k LIFO, TLS handle) | {w1_tls_ir_nm} | — | — | {w1_tls_ir_per_op:+.1f} per operation against a direct owner |",
        f"| Callgrind `Ir` (W2 Slab Freelist 2k churn) | {w2_fl_ir_nm} | {w2_fl_ir_un} | {w2_fl_ir_det} | {w2_fl_ir_delta} |",
        f"| Callgrind `Ir` (W2 Slab Bitmap 2k churn) | {w2_bm_ir_nm} | {w2_bm_ir_un} | {w2_bm_ir_det} | {w2_bm_ir_delta} |",
        f"| Callgrind `Ir` (W2 Hybrid 2k churn) | {w2_hyb_ir_nm} | {w2_hyb_ir_un} | {w2_hyb_ir_det} | {w2_hyb_ir_delta} |",
        f"| Callgrind `Ir` (W3 Epoch 64 frames) | {w3_ir_nm} | {w3_ir_un} | {w3_ir_det} | {w3_ir_delta} |",
        f"| Callgrind `Ir` (W3 Hybrid::epoch 64 frames) | {w3_hyb_ir_nm} | {w3_hyb_ir_un} | {w3_hyb_ir_det} | {w3_hyb_ir_delta} |",
        f"| Callgrind `Ir` (W4 TLSF 2 cycles) | {w4_ir_nm} | {w4_ir_un} | {w4_ir_det} | {w4_ir_delta} |",
        f"| Callgrind `Ir` (W4 Hybrid 2 cycles) | {w4_hyb_ir_nm} | {w4_hyb_ir_un} | {w4_hyb_ir_det} | {w4_hyb_ir_delta} |",
        f"| Callgrind `Ir` (W5 TLSF 1024 ops) | {w5_ir_nm} | {w5_ir_un} | {w5_ir_det} | {w5_ir_delta} |",
        f"| Callgrind `Ir` (W5 Hybrid 1024 ops) | {w5_hyb_ir_nm} | {w5_hyb_ir_un} | {w5_hyb_ir_det} | {w5_hyb_ir_delta} |",
        f"| Callgrind `Ir` (W6 SyncHybrid 1T 1k ops) | {w6_sync_ir_nm} | {w6_sync_ir_un} | {w6_sync_ir_det} | {w6_sync_ir_delta} |",
    ]

    errors = []
    for label, delta in [
        ("LocalSlabArena[Freelist]", w1_fl_size_delta),
        ("LocalSlabArena[Bitmap]", w1_bm_size_delta),
        ("LocalHybridArena", w1_hyb_size_delta),
        ("LocalEpochArena", w3_size_delta),
        ("LocalTlsfArena", w4_size_delta),
        ("SyncHybridArena", w6_size_delta),
    ]:
        if delta != 0:
            errors.append(f"{label} NoMetrics size_of delta is non-zero: {delta} bytes")
    for name, tag, nm, un, det, delta in [
        ("W1[Freelist]", "w1fl", w1_fl_ir_nm, w1_fl_ir_un, w1_fl_ir_det, w1_fl_ir_delta),
        ("W1[Bitmap]", "w1bm", w1_bm_ir_nm, w1_bm_ir_un, w1_bm_ir_det, w1_bm_ir_delta),
        ("W1[Hybrid]", "w1hyb", w1_hyb_ir_nm, w1_hyb_ir_un, w1_hyb_ir_det, w1_hyb_ir_delta),
        ("W2[Freelist]", "w2fl", w2_fl_ir_nm, w2_fl_ir_un, w2_fl_ir_det, w2_fl_ir_delta),
        ("W2[Bitmap]", "w2bm", w2_bm_ir_nm, w2_bm_ir_un, w2_bm_ir_det, w2_bm_ir_delta),
        ("W2[Hybrid]", "w2hyb", w2_hyb_ir_nm, w2_hyb_ir_un, w2_hyb_ir_det, w2_hyb_ir_delta),
        ("W3", "w3", w3_ir_nm, w3_ir_un, w3_ir_det, w3_ir_delta),
        ("W3[Hybrid::epoch]", "w3hyb", w3_hyb_ir_nm, w3_hyb_ir_un, w3_hyb_ir_det, w3_hyb_ir_delta),
        ("W4", "w4", w4_ir_nm, w4_ir_un, w4_ir_det, w4_ir_delta),
        ("W4[Hybrid]", "w4hyb", w4_hyb_ir_nm, w4_hyb_ir_un, w4_hyb_ir_det, w4_hyb_ir_delta),
        ("W5", "w5", w5_ir_nm, w5_ir_un, w5_ir_det, w5_ir_delta),
        ("W5[Hybrid]", "w5hyb", w5_hyb_ir_nm, w5_hyb_ir_un, w5_hyb_ir_det, w5_hyb_ir_delta),
        ("W6[SyncHybrid 1T]", "w6sync", w6_sync_ir_nm, w6_sync_ir_un, w6_sync_ir_det, w6_sync_ir_delta),
    ]:
        if delta != 0:
            errors.append(f"{name} NoMetrics Callgrind Ir delta is non-zero: {delta} ({nm} vs {un})")
            print_callgrind_fn_diff(
                name, work_dir / f"cg.{tag}.nm.out", work_dir / f"cg.{tag}.un.out"
            )
        if nm <= 0 or det <= nm:
            errors.append(f"{name} expected 0 < Ir(NoMetrics) < Ir(DetailedMetrics), got {nm} vs {det}")

    if w1_tls_ir_nm <= 0:
        errors.append(f"W1[Hybrid, TLS handle] expected Ir above 0, got {w1_tls_ir_nm}")

    if args.base_dir:
        base_root = pathlib.Path(args.base_dir).resolve()
        base_bins: dict[str, pathlib.Path] = {}
        for label, bench_name, toggle_fn, flag, head_ir, out_tag in [
            ("W1[Freelist]", "w1_slab", "rarena_w1_freelist_hot_nometrics", "--callgrind-nometrics", w1_fl_ir_nm, "w1fl"),
            ("W1[Bitmap]", "w1_slab", "rarena_w1_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", w1_bm_ir_nm, "w1bm"),
            ("W2[Freelist]", "w2_churn", "rarena_w2_freelist_hot_nometrics", "--callgrind-nometrics", w2_fl_ir_nm, "w2fl"),
            ("W2[Bitmap]", "w2_churn", "rarena_w2_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", w2_bm_ir_nm, "w2bm"),
            ("W3", "w3_epoch", "rarena_w3_hot_nometrics", "--callgrind-nometrics", w3_ir_nm, "w3"),
            ("W4", "w4_tlsf", "rarena_w4_hot_nometrics", "--callgrind-nometrics", w4_ir_nm, "w4"),
            ("W5", "w5_overaligned", "rarena_w5_hot_nometrics", "--callgrind-nometrics", w5_ir_nm, "w5"),
        ]:
            if (base_root / "rarena-allocator" / "benches" / f"{bench_name}.rs").exists():
                if bench_name not in base_bins:
                    base_bins[bench_name] = build_bench(base_root, bench_name)
                base_ir = run_callgrind(
                    base_bins[bench_name], toggle_fn, flag, work_dir / f"cg.{out_tag}.base.out"
                )
                ratio = head_ir / base_ir
                rows.append(
                    f"| {label} Regression `Ir` (`head / merge-base`, gate `<= 1.02`) | {head_ir} | {base_ir} (base) | — | {ratio:.6f}x |"
                )
                if ratio > 1.02:
                    errors.append(
                        f"{label} Callgrind Ir regression ratio {ratio:.6f} exceeds 1.02 ({head_ir} vs base {base_ir})"
                    )

    rows.append("")
    table = "\n".join(rows)
    print(table)
    if args.summary_out:
        with open(args.summary_out, "a", encoding="utf-8") as f:
            f.write(table + "\n")

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    print("check_nometrics_parity.py: PASS (0 bytes / 0 instructions delta)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
