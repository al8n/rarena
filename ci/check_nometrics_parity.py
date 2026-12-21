#!/usr/bin/env python3
"""Verify 0-byte and 0-instruction Callgrind Ir parity for NoMetrics (Revision 8 §7.2).

Compiles the real workspace `w3_epoch` benchmark alongside a genuinely uninstrumented
copy (with the `Accounting::metrics` field and every `metrics.record_*` call removed
from `local.rs`) in a temporary directory, then compares:
  1. `size_of` of `LocalEpochArena<..., NoMetrics>` vs uninstrumented (`0` bytes delta)
  2. Callgrind `Ir` of `rarena_w3_hot_nometrics` vs uninstrumented (`0` instructions delta)
  3. Callgrind `Ir` of `rarena_w3_hot_nometrics` < `rarena_w3_hot_detailed`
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


def strip_metrics_from_local_rs(source: str) -> str:
    """Produce a genuinely uninstrumented local.rs with zero MetricsTracker field or calls."""
    out = source
    if out.count("  metrics: M,\n") != 1:
        raise ValueError("Expected exactly one Accounting metrics field")
    out = out.replace("  metrics: M,\n", "  _metrics: PhantomData<M>,\n", 1)
    snapshot = "      metrics: self.counts.metrics.snapshot(),\n"
    if snapshot not in out:
        raise ValueError("Expected at least one metrics snapshot")
    out = out.replace(snapshot, "      metrics: None,\n")

    # Remove every metrics.record_* statement and empty conditional guard around them.
    patterns = [
        r"\n[ \t]*counts\.metrics\.record_failed_alloc\(\);",
        r"\n[ \t]*counts\s*\n?[ \t]*\.metrics\s*\n?[ \t]*\.record_region_alloc\([^;]*\);",
        r"\n[ \t]*counts\.metrics\.record_fallback_alloc\([^;]*\);",
        r"\n[ \t]*counts\.metrics\.record_region_dealloc\([^;]*\);",
        r"\n[ \t]*if outcome\.tail_lifo_hit \{\s*\n[ \t]*counts\.metrics\.record_tail_lifo_hit\(\);\s*\n[ \t]*\}",
        r"\n[ \t]*counts\.metrics\.record_fallback_dealloc\(\);",
        r"\n[ \t]*self\s*\n?[ \t]*\.backend\(\)\s*\n?[ \t]*\.counts_mut\(\)\s*\n?[ \t]*\.metrics\s*\n?[ \t]*\.record_global_to_global_realloc\([^;]*\);",
        (
            r"\n[ \t]*let metrics = &mut self\.backend\(\)\.counts_mut\(\)\.metrics;\s*"
            r"\n[ \t]*metrics\.record_region_to_region_realloc\([^;]*\);\s*"
            r"\n[ \t]*if outcome\.tail_lifo_hit \{\s*"
            r"\n[ \t]*metrics\.record_tail_lifo_hit\(\);\s*"
            r"\n[ \t]*\}\s*"
            r"\n[ \t]*if new\.size\(\) > old\.size\(\) \{\s*"
            r"\n[ \t]*metrics\.record_in_place_grow_hit\(\);\s*"
            r"\n[ \t]*\}"
        ),
        r"\n[ \t]*counts\s*\n?[ \t]*\.metrics\s*\n?[ \t]*\.record_region_to_global_realloc\([^;]*\);",
        r"\n[ \t]*counts\s*\n?[ \t]*\.metrics\s*\n?[ \t]*\.record_region_to_region_realloc\([^;]*\);",
    ]
    for pat in patterns:
        out, n = re.subn(pat, "", out)
        if n == 0:
            raise ValueError(f"Expected to strip metrics pattern, matched 0 times:\n{pat}")

    # These results and fields are needed only for the removed accounting.
    outcome = "let outcome = unsafe { self.backend().deallocate_region(off, old) };"
    if out.count(outcome) != 2:
        raise ValueError("Expected two region deallocation outcomes")
    out = out.replace(outcome, "let _ = unsafe { self.backend().deallocate_region(off, old) };")
    for name in ("DeallocOutcome", "InPlaceResize"):
        declaration = f"pub struct {name} {{"
        if out.count(declaration) != 1:
            raise ValueError(f"Expected exactly one {name} declaration")
        out = out.replace(declaration, f"#[allow(dead_code)]\n{declaration}", 1)

    if ".metrics" in out or "record_region_alloc" in out or "record_tail_lifo_hit" in out:
        raise ValueError("Residual metrics instrumentation remained after stripping local.rs")
    return out


def parse_callgrind_ir(path: pathlib.Path) -> int:
    text = path.read_text(encoding="utf-8")
    for line in text.splitlines():
        if line.startswith("summary:"):
            parts = line.split()
            if len(parts) >= 2:
                return int(parts[1])
    raise ValueError(f"Missing Callgrind summary line in {path}")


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


def measure_size(bench_bin: pathlib.Path) -> int:
    out = subprocess.check_output([str(bench_bin), "--print-nometrics-size"], text=True).strip()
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
    local_rs = pathlib.Path("rarena-allocator/src/mem/local.rs")
    if local_rs.exists():
        stripped = strip_metrics_from_local_rs(local_rs.read_text(encoding="utf-8"))
        assert "_metrics: PhantomData<M>," in stripped
        assert ".metrics" not in stripped

    sample = "# callgrind format\nevents: Ir\nsummary: 1234567\n"
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "cg.out"
        p.write_text(sample, encoding="utf-8")
        assert parse_callgrind_ir(p) == 1234567

    print("check_nometrics_parity.py selftest: OK")
    return 0


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Check 0-byte and 0-Ir NoMetrics parity")
    ap.add_argument("--selftest", action="store_true", help="Run offline selftests")
    ap.add_argument("--repo-root", default=".", help="Workspace root directory")
    ap.add_argument("--base-dir", help="Optional merge-base checkout directory for W3 Ir regression check (<= 1.02)")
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

    real_w3 = build_bench(repo_root, "w3_epoch")
    uninstr_w3 = build_bench(uninstr_dir, "w3_epoch")
    real_w4 = build_bench(repo_root, "w4_tlsf")
    uninstr_w4 = build_bench(uninstr_dir, "w4_tlsf")
    real_w5 = build_bench(repo_root, "w5_overaligned")
    uninstr_w5 = build_bench(uninstr_dir, "w5_overaligned")

    w3_size_real = measure_size(real_w3)
    w3_size_uninstr = measure_size(uninstr_w3)
    w3_size_delta = w3_size_real - w3_size_uninstr

    w4_size_real = measure_size(real_w4)
    w4_size_uninstr = measure_size(uninstr_w4)
    w4_size_delta = w4_size_real - w4_size_uninstr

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

    rows = [
        "## NoMetrics Callgrind `Ir` & `size_of` Parity",
        "",
        "| Metric | `NoMetrics` | Uninstrumented | `DetailedMetrics` | Delta (`NoMetrics - Uninstr`) |",
        "| :--- | ---: | ---: | ---: | ---: |",
        f"| `size_of::<LocalEpochArena>()` (bytes) | {w3_size_real} | {w3_size_uninstr} | — | {w3_size_delta} |",
        f"| `size_of::<LocalTlsfArena>()` (bytes) | {w4_size_real} | {w4_size_uninstr} | — | {w4_size_delta} |",
        f"| Callgrind `Ir` (W3 Epoch 64 frames) | {w3_ir_nm} | {w3_ir_un} | {w3_ir_det} | {w3_ir_delta} |",
        f"| Callgrind `Ir` (W4 TLSF 2 cycles) | {w4_ir_nm} | {w4_ir_un} | {w4_ir_det} | {w4_ir_delta} |",
        f"| Callgrind `Ir` (W5 TLSF 1024 ops) | {w5_ir_nm} | {w5_ir_un} | {w5_ir_det} | {w5_ir_delta} |",
    ]

    errors = []
    if w3_size_delta != 0:
        errors.append(f"LocalEpochArena NoMetrics size_of delta is non-zero: {w3_size_delta} bytes")
    if w4_size_delta != 0:
        errors.append(f"LocalTlsfArena NoMetrics size_of delta is non-zero: {w4_size_delta} bytes")
    for name, nm, un, det, delta in [
        ("W3", w3_ir_nm, w3_ir_un, w3_ir_det, w3_ir_delta),
        ("W4", w4_ir_nm, w4_ir_un, w4_ir_det, w4_ir_delta),
        ("W5", w5_ir_nm, w5_ir_un, w5_ir_det, w5_ir_delta),
    ]:
        if delta != 0:
            errors.append(f"{name} NoMetrics Callgrind Ir delta is non-zero: {delta} ({nm} vs {un})")
        if nm <= 0 or det <= nm:
            errors.append(f"{name} expected 0 < Ir(NoMetrics) < Ir(DetailedMetrics), got {nm} vs {det}")

    if args.base_dir:
        base_root = pathlib.Path(args.base_dir).resolve()
        if (base_root / "rarena-allocator" / "benches" / "w3_epoch.rs").exists():
            base_w3 = build_bench(base_root, "w3_epoch")
            w3_ir_base = run_callgrind(
                base_w3, "rarena_w3_hot_nometrics", "--callgrind-nometrics", work_dir / "cg.w3.base.out"
            )
            ratio = w3_ir_nm / w3_ir_base
            rows.append(
                f"| W3 Regression `Ir` (`head / merge-base`, gate `<= 1.02`) | {w3_ir_nm} | {w3_ir_base} (base) | — | {ratio:.6f}x |"
            )
            if ratio > 1.02:
                errors.append(
                    f"W3 Callgrind Ir regression ratio {ratio:.6f} exceeds 1.02 ({w3_ir_nm} vs base {w3_ir_base})"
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
