#!/usr/bin/env python3
"""Statistical ABBA benchmark gate evaluator for rarena.

Implements:
- Paired ABBA block ratio: R_i = ((A1 + A2) / 2) / ((B1 + B2) / 2)
- Mandatory intra-block CV rejection (> 0.15) with hard cap of 3 rejected blocks per run. A workload
  with threads has none (--max-cv inf): there a single sample can wait for the scheduler, which says
  nothing about the runner, and the medians of the blocks ignore it
- Percentile bootstrap over geometric mean of N=10 block ratios with B=10,000 resamples
  and fixed SplitMix64 seed 0xB007_5747_0000_0001
- Fail-closed conflicting-rerun tie-break (up to 2 fresh reruns on INCONCLUSIVE:
  any FAIL -> FAIL; 2 consecutive PASS -> PASS; else INCONCLUSIVE)
"""

from __future__ import annotations

import argparse
import json
import math
import pathlib
import statistics
import subprocess
import sys
from typing import Callable, Dict, List, Mapping, Sequence, Tuple


BOOTSTRAP_SEED = 0xB007_5747_0000_0001
BOOTSTRAP_RESAMPLES = 10_000
MAX_HALF_BLOCK_CV = 0.15
MAX_REJECTED_BLOCKS = 3
MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E37_79B9_7F4A_7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58_476D_1CE4_E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D0_49BB_1331_11EB) & MASK64
        return (z ^ (z >> 31)) & MASK64


def sample_cv(samples: Sequence[float]) -> float:
    if len(samples) < 2:
        raise ValueError("Need at least 2 samples to compute CV")
    mean = statistics.fmean(samples)
    if mean <= 0.0:
        raise ValueError(f"Non-positive sample mean: {mean}")
    stdev = statistics.stdev(samples)
    return stdev / mean


def eval_single_run(
    blocks: Sequence[Dict[str, Sequence[float]]],
    threshold: float | None,
    *,
    required_blocks: int = 10,
    max_rejected: int = MAX_REJECTED_BLOCKS,
    max_cv: float = MAX_HALF_BLOCK_CV,
    resamples: int = BOOTSTRAP_RESAMPLES,
    seed: int = BOOTSTRAP_SEED,
) -> Dict[str, object]:
    accepted_ratios: List[float] = []
    rejected = 0

    for blk in blocks:
        cvs = [sample_cv(blk[k]) for k in ("a1", "b1", "b2", "a2")]
        if max(cvs) > max_cv:
            rejected += 1
            if rejected > max_rejected:
                return {
                    "verdict": "INCONCLUSIVE",
                    "reason": "noisy runner (exceeded rejected-block cap)",
                    "rejected_blocks": rejected,
                    "accepted_blocks": len(accepted_ratios),
                    "geom_mean": None,
                    "ci_lo": None,
                    "ci_hi": None,
                    "threshold": threshold,
                }
            continue
        a1 = statistics.median(blk["a1"])
        b1 = statistics.median(blk["b1"])
        b2 = statistics.median(blk["b2"])
        a2 = statistics.median(blk["a2"])
        if (b1 + b2) <= 0.0 or (a1 + a2) <= 0.0:
            raise ValueError("Non-positive half-block median")
        ratio = ((a1 + a2) * 0.5) / ((b1 + b2) * 0.5)
        accepted_ratios.append(ratio)
        if len(accepted_ratios) == required_blocks:
            break

    if len(accepted_ratios) < required_blocks:
        return {
            "verdict": "INCONCLUSIVE",
            "reason": f"insufficient accepted blocks ({len(accepted_ratios)}/{required_blocks})",
            "rejected_blocks": rejected,
            "accepted_blocks": len(accepted_ratios),
            "geom_mean": None,
            "ci_lo": None,
            "ci_hi": None,
            "threshold": threshold,
        }

    logs = [math.log(r) for r in accepted_ratios]
    n = len(logs)
    geom_mean = math.exp(sum(logs) / n)

    rng = SplitMix64(seed)
    boot: List[float] = []
    for _ in range(resamples):
        s = 0.0
        for _ in range(n):
            s += logs[rng.next_u64() % n]
        boot.append(math.exp(s / n))
    boot.sort()
    lo_idx = int(0.025 * resamples)
    hi_idx = min(resamples - 1, int(0.975 * resamples))
    ci_lo = boot[lo_idx]
    ci_hi = boot[hi_idx]

    if threshold is None:
        verdict = "INFORMATIONAL"
    elif ci_hi <= threshold:
        verdict = "PASS"
    elif ci_lo > threshold:
        verdict = "FAIL"
    else:
        verdict = "INCONCLUSIVE"

    return {
        "verdict": verdict,
        "reason": None,
        "rejected_blocks": rejected,
        "accepted_blocks": n,
        "geom_mean": geom_mean,
        "ci_lo": ci_lo,
        "ci_hi": ci_hi,
        "threshold": threshold,
        "block_ratios": accepted_ratios,
    }


def resolve_rerun_verdicts(initial: str, reruns: Sequence[str]) -> str:
    """Fail-closed conflicting-rerun tie-break."""
    if initial in ("PASS", "FAIL", "INFORMATIONAL"):
        return initial
    if initial != "INCONCLUSIVE":
        raise ValueError(f"Unknown verdict: {initial}")
    consecutive_pass = 0
    for v in reruns:
        if v == "FAIL":
            return "FAIL"
        if v == "PASS":
            consecutive_pass += 1
            if consecutive_pass >= 2:
                return "PASS"
        else:
            consecutive_pass = 0
    return "INCONCLUSIVE"


def format_run(run: Mapping[str, object]) -> Tuple[str, str]:
    """The geometric mean of a run and its confidence interval."""
    if run["geom_mean"] is None:
        return "n/a", "n/a"
    return f"{run['geom_mean']:.4f}", f"[{run['ci_lo']:.4f}, {run['ci_hi']:.4f}]"


def annotation(label: str, contender: str, report: Mapping[str, object], enforced: bool) -> str | None:
    """The workflow command that makes GitHub show a row that is above its threshold, or has decided nothing,
    and does not fail the job.

    An inconclusive gate never fails: on shared runners it would fail most of the time, and nobody reads
    a gate that is red by noise.
    """
    verdict = report["final_verdict"]
    if report["threshold"] is None or not (verdict == "INCONCLUSIVE" or verdict == "FAIL" and not enforced):
        return None
    title = f"{label} vs {contender} is {'inconclusive' if verdict == 'INCONCLUSIVE' else 'above its threshold'}"
    # A colon would end the title, and labels can have some.
    for char, code in ("%", "%25"), (":", "%3A"), (",", "%2C"):
        title = title.replace(char, code)
    run = report["runs"][-1]
    found = " ".join(format_run(run)) if run["reason"] is None else run["reason"]
    return f"::warning title={title}::{found}, the threshold is {report['threshold']:.2f}"


def tally(reports: Sequence[Mapping[str, object]]) -> str:
    """How the gates of a job have ended. A row without a threshold is no gate."""
    verdicts = [report["final_verdict"] for report in reports if report["threshold"] is not None]
    return (
        f"Rows with a threshold: {verdicts.count('PASS')} passed, {verdicts.count('FAIL')} failed, "
        f"{verdicts.count('INCONCLUSIVE')} inconclusive."
    )


def mean_of_rows(reports: Sequence[Mapping[str, object]], threshold: float) -> Tuple[List[str], bool]:
    """The geometric mean of all rows against each contender, as rows of the summary, and whether all of
    them are at most `threshold`.

    A mean without all of its rows would say something else. So it is inconclusive, and does not fail.
    """
    lines = []
    holds = True
    for contender in sorted({str(report["contender"]) for report in reports}):
        rows = {
            str(report["variant"]): report["runs"][-1]["geom_mean"]
            for report in reports if report["contender"] == contender
        }
        if None in rows.values():
            mean, worst, verdict = "n/a", "n/a", "INCONCLUSIVE"
        else:
            value = math.exp(statistics.fmean(math.log(row) for row in rows.values()))
            name = max(rows, key=rows.__getitem__)
            mean, worst = f"{value:.4f}", f"the worst is {name}, {rows[name]:.4f}"
            verdict = "PASS" if value <= threshold else "FAIL"
            holds = holds and value <= threshold
        lines.append(f"| All {len(rows)} rows vs {contender} | {mean} | {worst} | <= {threshold:.2f} | {verdict} |")
    return lines, holds


def run_selftest() -> int:
    # 1. Clean PASS
    good_blocks = [
        {"a1": [10.0] * 100, "b1": [40.0] * 100, "b2": [40.0] * 100, "a2": [10.0] * 100}
        for _ in range(10)
    ]
    res = eval_single_run(good_blocks, threshold=0.33, resamples=500)
    assert res["verdict"] == "PASS", res
    assert abs(float(res["geom_mean"]) - 0.25) < 1e-9

    # 2. Clean FAIL
    bad_blocks = [
        {"a1": [50.0] * 100, "b1": [40.0] * 100, "b2": [40.0] * 100, "a2": [50.0] * 100}
        for _ in range(10)
    ]
    res_fail = eval_single_run(bad_blocks, threshold=0.33, resamples=500)
    assert res_fail["verdict"] == "FAIL", res_fail

    # 3. CV > 0.15 rejection cap (> 3 aborts as INCONCLUSIVE noisy runner)
    noisy = {"a1": [1.0, 100.0] * 50, "b1": [40.0] * 100, "b2": [40.0] * 100, "a2": [10.0] * 100}
    res_noisy = eval_single_run([noisy] * 4 + good_blocks, threshold=0.33, resamples=500)
    assert res_noisy["verdict"] == "INCONCLUSIVE"
    assert res_noisy["rejected_blocks"] == 4

    # 4. Exactly 3 noisy blocks rejected + 10 clean blocks -> PASS
    res_recover = eval_single_run([noisy] * 3 + good_blocks, threshold=0.33, resamples=500)
    assert res_recover["verdict"] == "PASS", res_recover
    assert res_recover["rejected_blocks"] == 3

    # A workload with threads is judged by its medians alone
    waited = {"a1": [10.0] * 99 + [5000.0], "b1": [40.0] * 100, "b2": [40.0] * 100, "a2": [10.0] * 100}
    assert eval_single_run([waited] * 10, threshold=0.33, resamples=500)["verdict"] == "INCONCLUSIVE"
    res_waited = eval_single_run([waited] * 10, threshold=0.33, max_cv=math.inf, resamples=500)
    assert res_waited["verdict"] == "PASS" and res_waited["rejected_blocks"] == 0
    assert abs(float(res_waited["geom_mean"]) - 0.25) < 1e-9

    # 5. Fail-closed tie-break tests
    assert resolve_rerun_verdicts("PASS", []) == "PASS"
    assert resolve_rerun_verdicts("FAIL", []) == "FAIL"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["PASS", "FAIL"]) == "FAIL"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["FAIL", "PASS"]) == "FAIL"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["PASS", "PASS"]) == "PASS"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["PASS", "INCONCLUSIVE"]) == "INCONCLUSIVE"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["INCONCLUSIVE", "PASS"]) == "INCONCLUSIVE"

    # 6. A gate that has decided nothing is shown, and counted
    def report(verdict: str, threshold: float | None, run: Mapping[str, object] = res_fail) -> Dict[str, object]:
        return {"final_verdict": verdict, "threshold": threshold, "runs": [run]}

    undecided = report("INCONCLUSIVE", 1.35)
    for enforced in (True, False):
        assert annotation("W3[Hybrid::epoch]", "bumpalo", undecided, enforced) == (
            "::warning title=W3[Hybrid%3A%3Aepoch] vs bumpalo is inconclusive::"
            "1.2500 [1.2500, 1.2500], the threshold is 1.35"
        )
    assert annotation("W1", "rlsf", report("INCONCLUSIVE", 1.35, res_noisy), True) == (
        "::warning title=W1 vs rlsf is inconclusive::"
        "noisy runner (exceeded rejected-block cap), the threshold is 1.35"
    )
    decided = [report("PASS", 1.35), report("FAIL", 1.20)]
    noisy_row_without_gate = report("INCONCLUSIVE", None)
    for quiet in (*decided, noisy_row_without_gate, report("INFORMATIONAL", None)):
        assert annotation("W1", "rlsf", quiet, True) is None
    # A row that does not fail the job says that it is above its threshold
    assert annotation("W1", "rlsf", decided[0], False) is None
    assert annotation("W1", "rlsf", decided[1], False) == (
        "::warning title=W1 vs rlsf is above its threshold::"
        "1.2500 [1.2500, 1.2500], the threshold is 1.20"
    )
    assert tally([undecided, *decided, noisy_row_without_gate, report("PASS", 1.0)]) == (
        "Rows with a threshold: 2 passed, 1 failed, 1 inconclusive."
    )

    # 7. Two builds in turns: the row of the base is what the contender is elsewhere
    def bench(path: str, _contender: str, blocks: int, samples: int, _variant: str | None) -> Dict[str, object]:
        ours = [10.0 if path == "head" else 40.0] * samples
        return {"blocks": [{"a1": ours, "b1": [1.0] * samples, "b2": [1.0] * samples, "a2": ours}] * blocks}

    in_turns = invoke_in_turns("head", "base", 10, 50, None, bench)
    assert len(in_turns) == 10 and len(in_turns[0]["a1"]) == 100
    res_turns = eval_single_run(in_turns, threshold=1.10, resamples=500)
    assert res_turns["verdict"] == "PASS" and abs(float(res_turns["geom_mean"]) - 0.25) < 1e-9

    # 8. The mean of several rows
    def row(name: str, contender: str, geom_mean: float | None) -> Dict[str, object]:
        return {"variant": name, "contender": contender, "runs": [{"geom_mean": None}, {"geom_mean": geom_mean}]}

    rows = [row("a", "x", 0.5), row("b", "x", 1.28), row("a", "y", 0.8), row("b", "y", 0.7)]
    lines, holds = mean_of_rows(rows, 0.9)
    assert holds and lines == [
        "| All 2 rows vs x | 0.8000 | the worst is b, 1.2800 | <= 0.90 | PASS |",
        "| All 2 rows vs y | 0.7483 | the worst is a, 0.8000 | <= 0.90 | PASS |",
    ]
    lines, holds = mean_of_rows([*rows, row("c", "y", 1.5)], 0.9)
    assert not holds and lines[0].endswith("| PASS |") and lines[1].endswith("| FAIL |")
    lines, holds = mean_of_rows([row("a", "x", None), row("b", "x", 2.0)], 1.0)
    assert holds and lines == ["| All 2 rows vs x | n/a | n/a | <= 1.00 | INCONCLUSIVE |"]

    print("abba_w3.py selftest: OK")
    return 0


def invoke_bench(
    bench_bin: str,
    contender: str,
    max_blocks: int,
    samples: int,
    variant: str | None = None,
) -> Dict[str, object]:
    cmd = [
        bench_bin,
        "--abba-json",
        "--contender",
        contender,
        "--max-blocks",
        str(max_blocks),
        "--samples",
        str(samples),
    ]
    if variant is not None:
        cmd.extend(["--variant", variant])
    out = subprocess.check_output(cmd, text=True)
    return json.loads(out)


def invoke_in_turns(
    bench_bin: str,
    base_bin: str,
    blocks: int,
    samples: int,
    variant: str | None,
    invoke: Callable[..., Dict[str, object]] = invoke_bench,
) -> List[Dict[str, List[float]]]:
    """Blocks like those of a bench, where A is our row in one build and B the same row in another.

    Each part of a block is a process of its own. The bench times a contender too, which nobody reads here.
    """
    def ours(path: str) -> List[float]:
        block = invoke(path, "system", 1, samples, variant)["blocks"][0]
        return [*block["a1"], *block["a2"]]

    return [
        {"a1": ours(bench_bin), "b1": ours(base_bin), "b2": ours(base_bin), "a2": ours(bench_bin)}
        for _ in range(blocks)
    ]


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Run and evaluate rarena ABBA benchmark gate")
    ap.add_argument("--selftest", action="store_true", help="Run offline statistical selftests")
    ap.add_argument("--bench-bin", help="Path to compiled benchmark binary")
    ap.add_argument("--workload", default="W3_json_packvec_frame", help="Workload ID for report")
    ap.add_argument("--label", default="W3", help="Short workload label for summary table")
    ap.add_argument("--contender", help="Contender name (system, bumpalo, rlsf, mimalloc3, jemalloc)")
    ap.add_argument("--base-bin", help="Compare with the same row of this build, instead of a contender")
    ap.add_argument("--variant", default=None, help="Optional rarena variant flag (e.g. freelist, bitmap)")
    ap.add_argument("--threshold", type=float, default=None, help="Gate CI_hi threshold (omit for Informational)")
    ap.add_argument("--blocks", type=int, default=10, help="Required accepted ABBA blocks (default: 10)")
    ap.add_argument("--samples", type=int, default=100, help="Samples per half-block (default: 100)")
    ap.add_argument(
        "--max-cv", type=float, default=MAX_HALF_BLOCK_CV,
        help="Reject a block if the samples of one of its halves vary more (default: 0.15)",
    )
    ap.add_argument("--json-out", help="Optional path to write JSON evaluation report")
    ap.add_argument("--enforce", action="store_true", help="Exit non-zero if final verdict is FAIL")
    ap.add_argument("--tally", metavar="DIR", help="Only count the verdicts in the JSON reports of a directory")
    ap.add_argument(
        "--mean", metavar="DIR",
        help="Only judge the geometric mean of all rows in a directory against --threshold, for each contender",
    )
    args = ap.parse_args(argv)

    if args.selftest:
        return run_selftest()
    def reports_in(directory: str) -> List[Dict[str, object]]:
        paths = sorted(pathlib.Path(directory).glob("*.json"))
        return [json.loads(path.read_text(encoding="utf-8")) for path in paths]

    if args.tally:
        print(f"\n{tally(reports_in(args.tally))}")
        return 0
    if args.mean:
        if args.threshold is None:
            ap.error("--mean needs --threshold")
        lines, holds = mean_of_rows(reports_in(args.mean), args.threshold)
        print("\n".join(lines))
        if not holds:
            print(f"::warning title=The mean of all rows is above its threshold::{' '.join(lines)}", file=sys.stderr)
        return 1 if args.enforce and not holds else 0

    if not args.bench_bin or bool(args.contender) == bool(args.base_bin):
        ap.error("--bench-bin and either --contender or --base-bin are required unless --selftest is set")

    max_blocks = args.blocks + MAX_REJECTED_BLOCKS + 1
    contender = args.contender or "the merge base"

    def run() -> Dict[str, object]:
        if args.base_bin:
            raw = {"blocks": invoke_in_turns(args.bench_bin, args.base_bin, max_blocks, args.samples, args.variant)}
        else:
            raw = invoke_bench(args.bench_bin, args.contender, max_blocks, args.samples, args.variant)
        evaluated = eval_single_run(raw["blocks"], args.threshold, required_blocks=args.blocks, max_cv=args.max_cv)
        evaluated["checksum"] = raw.get("checksum")
        return evaluated

    eval0 = run()
    runs: List[Dict[str, object]] = [eval0]
    rerun_verdicts: List[str] = []
    if eval0["verdict"] == "INCONCLUSIVE":
        for _ in range(2):
            ev = run()
            runs.append(ev)
            rerun_verdicts.append(str(ev["verdict"]))
            if ev["verdict"] == "FAIL":
                break

    final_verdict = resolve_rerun_verdicts(str(eval0["verdict"]), rerun_verdicts)
    report = {
        "workload": args.workload,
        "variant": args.variant,
        "contender": contender,
        "threshold": args.threshold,
        "final_verdict": final_verdict,
        "runs": runs,
    }
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)

    gm, ci = format_run(runs[-1])
    thr = f"<= {args.threshold:.2f}" if args.threshold is not None else "Informational"
    print(f"| {args.label} vs {contender} | {gm} | {ci} | {thr} | {final_verdict} |")
    warning = annotation(args.label, contender, report, args.enforce)
    if warning:
        # Standard output is the Markdown summary. GitHub reads commands from standard error as well.
        print(warning, file=sys.stderr)

    if args.enforce and final_verdict == "FAIL":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
