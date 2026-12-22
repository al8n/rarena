#!/usr/bin/env python3
"""Deterministic Callgrind (Ir, D1mr, DLmr) evaluator for rarena offset benchmarks."""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys
from typing import Dict, Sequence, Tuple


def parse_callgrind_summary(text: str) -> Dict[str, int]:
    """Parse Callgrind `events:` and `summary:` lines into a metric map."""
    events: list[str] | None = None
    summary: list[int] | None = None
    for raw in text.splitlines():
        line = raw.strip()
        if line.startswith("events:"):
            events = line.split()[1:]
        elif line.startswith("summary:"):
            summary = [int(tok) for tok in line.split()[1:]]
    if not events or summary is None:
        raise ValueError("Missing Callgrind events or summary line")
    out: Dict[str, int] = {}
    for idx, name in enumerate(events):
        out[name] = summary[idx] if idx < len(summary) else 0
    for req in ("Ir", "D1mr", "DLmr"):
        if req not in out:
            raise ValueError(f"Missing required Callgrind metric {req} (found {events})")
    return out


def eval_ratio(new_val: int, base_val: int, threshold: float | None) -> Tuple[float, str]:
    if base_val <= 0:
        raise ValueError(f"Non-positive baseline metric: {base_val}")
    ratio = new_val / base_val
    if threshold is None:
        return ratio, "INFO"
    return ratio, ("PASS" if ratio <= threshold else "FAIL")


def run_selftest() -> int:
    sample = "\n".join(
        [
            "version: 1",
            "creator: callgrind-3.22.0",
            "events: Ir Dr Dw I1mr D1mr D1mw ILmr DLmr DLmw",
            "summary: 100000 40000 20000 50 1200 800 10 300 100",
        ]
    )
    parsed = parse_callgrind_summary(sample)
    assert parsed["Ir"] == 100000
    assert parsed["D1mr"] == 1200
    assert parsed["DLmr"] == 300

    assert eval_ratio(40, 100, 0.50) == (0.40, "PASS")
    assert eval_ratio(51, 100, 0.50) == (0.51, "FAIL")
    assert eval_ratio(90, 100, None) == (0.90, "INFO")

    # Missing trailing zeros on summary line default to 0.
    short = "events: Ir D1mr DLmr\nsummary: 500 25\n"
    p_short = parse_callgrind_summary(short)
    assert p_short == {"Ir": 500, "D1mr": 25, "DLmr": 0}

    print("check_offset_callgrind.py selftest: OK")
    return 0


def run_callgrind(
    bench_bin: pathlib.Path,
    toggle_fn: str,
    case: str,
    out_file: pathlib.Path,
) -> Dict[str, int]:
    if out_file.exists():
        out_file.unlink()
    subprocess.run(
        [
            "valgrind",
            "--tool=callgrind",
            "--cache-sim=yes",
            "--collect-atstart=no",
            f"--toggle-collect={toggle_fn}",
            f"--callgrind-out-file={out_file}",
            str(bench_bin),
            "--callgrind",
            case,
        ],
        check=True,
    )
    return parse_callgrind_summary(out_file.read_text(encoding="utf-8"))


def build_offset_bench(repo_root: pathlib.Path) -> pathlib.Path:
    proc = subprocess.run(
        [
            "cargo",
            "bench",
            "-p",
            "rarena-allocator",
            "--no-default-features",
            "--features",
            "offset,std",
            "--bench",
            "offset_perf",
            "--no-run",
            "--message-format=json",
        ],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        if proc.stderr:
            sys.stderr.write(proc.stderr)
        proc.check_returncode()
    exes: list[pathlib.Path] = []
    for line in proc.stdout.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if (
            msg.get("reason") == "compiler-artifact"
            and msg.get("executable")
            and msg.get("target", {}).get("name") == "offset_perf"
        ):
            exes.append(pathlib.Path(msg["executable"]))
    if not exes:
        raise RuntimeError("offset_perf benchmark binary not found")
    return exes[-1]


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Evaluate offset benchmark Callgrind Ir/D1mr/DLmr gates")
    ap.add_argument("--selftest", action="store_true", help="Run offline parser and gate selftests")
    ap.add_argument("--repo-root", default=".", help="Workspace root directory")
    ap.add_argument("--bench-bin", help="Optional prebuilt offset_perf binary path")
    ap.add_argument("--work-dir", required=False, help="Directory for Callgrind outputs")
    ap.add_argument("--summary-out", help="Optional markdown summary path (e.g. GITHUB_STEP_SUMMARY)")
    args = ap.parse_args(argv)

    if args.selftest:
        return run_selftest()

    work_dir = pathlib.Path(args.work_dir or "target/offset-callgrind")
    work_dir.mkdir(parents=True, exist_ok=True)
    bench_bin = (
        pathlib.Path(args.bench_bin)
        if args.bench_bin
        else build_offset_bench(pathlib.Path(args.repo_root))
    )

    pairs = [
        ("O1 (v0.8 sub_bump vs v0.7 zeroed)", "o1_v08", "callgrind_o1_v08", "o1_v07", "callgrind_o1_v07", 0.50, None),
        ("O2-insert (v0.8 contiguous vs v0.7 3-way)", "o2_insert_v08", "callgrind_o2_insert_v08", "o2_insert_v07", "callgrind_o2_insert_v07", 0.45, None),
        ("O2-combined (insert + 16k reads locality)", "o2_v08", "callgrind_o2_v08", "o2_v07", "callgrind_o2_v07", 0.62, 0.75),
        ("O4 Optimistic (v1 O(1) vs v0 O(N))", "o4_opt_v08", "callgrind_o4_opt_v08", "o4_opt_v07", "callgrind_o4_opt_v07", 0.10, None),
        ("O4 Pessimistic (v1 O(1) vs v0 O(N))", "o4_pess_v08", "callgrind_o4_pess_v08", "o4_pess_v07", "callgrind_o4_pess_v07", 0.10, None),
    ]

    lines = [
        "## Offset Benchmark Callgrind Results (`Ir`, `D1mr`, `DLmr`)",
        "",
        "| Benchmark | Ir Ratio | Ir Gate | D1mr Ratio | D1mr Gate | DLmr Ratio | Verdict |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    failed = False
    report = []

    for label, c_new, fn_new, c_base, fn_base, ir_gate, d1_gate in pairs:
        m_new = run_callgrind(bench_bin, fn_new, c_new, work_dir / f"{c_new}.callgrind")
        m_base = run_callgrind(bench_bin, fn_base, c_base, work_dir / f"{c_base}.callgrind")

        ir_ratio, ir_v = eval_ratio(m_new["Ir"], m_base["Ir"], ir_gate)
        d1_ratio, d1_v = eval_ratio(m_new["D1mr"], m_base["D1mr"], d1_gate)
        dl_ratio = (m_new["DLmr"] / m_base["DLmr"]) if m_base["DLmr"] > 0 else 0.0

        verdict = "FAIL" if ("FAIL" in (ir_v, d1_v)) else "PASS"
        if verdict == "FAIL":
            failed = True

        ir_gate_s = f"<= {ir_gate:.2f}" if ir_gate is not None else "Info"
        d1_gate_s = f"<= {d1_gate:.2f}" if d1_gate is not None else "Info"
        row = (
            f"| {label} | {ir_ratio:.4f} ({m_new['Ir']}/{m_base['Ir']}) | {ir_gate_s} "
            f"| {d1_ratio:.4f} ({m_new['D1mr']}/{m_base['D1mr']}) | {d1_gate_s} "
            f"| {dl_ratio:.4f} ({m_new['DLmr']}/{m_base['DLmr']}) | {verdict} |"
        )
        lines.append(row)
        report.append(
            {
                "label": label,
                "new": m_new,
                "base": m_base,
                "ir_ratio": ir_ratio,
                "d1mr_ratio": d1_ratio,
                "dlmr_ratio": dl_ratio,
                "verdict": verdict,
            }
        )

    summary_md = "\n".join(lines) + "\n"
    print(summary_md)
    (work_dir / "callgrind_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    if args.summary_out:
        with open(args.summary_out, "a", encoding="utf-8") as f:
            f.write(summary_md)

    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
