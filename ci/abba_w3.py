#!/usr/bin/env python3
"""Statistical ABBA benchmark gate evaluator for rarena v0.8 (Revision 8 §7.2).

Implements:
- Paired ABBA block ratio: R_i = ((A1 + A2) / 2) / ((B1 + B2) / 2)
- Mandatory intra-block CV rejection (> 0.15) with hard cap of 3 rejected blocks per run
- Percentile bootstrap over geometric mean of N=10 block ratios with B=10,000 resamples
  and fixed SplitMix64 seed 0xB007_5747_0000_0001
- Fail-closed conflicting-rerun tie-break (up to 2 fresh reruns on INCONCLUSIVE:
  any FAIL -> FAIL; 2 consecutive PASS -> PASS; else INCONCLUSIVE)
"""

from __future__ import annotations

import argparse
import json
import math
import statistics
import subprocess
import sys
from typing import Dict, List, Sequence, Tuple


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
    """Fail-closed conflicting-rerun tie-break (Revision 8 §7.2)."""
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

    # 5. Fail-closed tie-break tests
    assert resolve_rerun_verdicts("PASS", []) == "PASS"
    assert resolve_rerun_verdicts("FAIL", []) == "FAIL"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["PASS", "FAIL"]) == "FAIL"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["FAIL", "PASS"]) == "FAIL"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["PASS", "PASS"]) == "PASS"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["PASS", "INCONCLUSIVE"]) == "INCONCLUSIVE"
    assert resolve_rerun_verdicts("INCONCLUSIVE", ["INCONCLUSIVE", "PASS"]) == "INCONCLUSIVE"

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


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Run and evaluate rarena ABBA benchmark gate")
    ap.add_argument("--selftest", action="store_true", help="Run offline statistical selftests")
    ap.add_argument("--bench-bin", help="Path to compiled benchmark binary")
    ap.add_argument("--workload", default="W3_json_packvec_frame", help="Workload ID for report")
    ap.add_argument("--label", default="W3", help="Short workload label for summary table")
    ap.add_argument("--contender", help="Contender name (system, bumpalo, rlsf, mimalloc3, jemalloc)")
    ap.add_argument("--variant", default=None, help="Optional rarena variant flag (e.g. freelist, bitmap)")
    ap.add_argument("--threshold", type=float, default=None, help="Gate CI_hi threshold (omit for Informational)")
    ap.add_argument("--blocks", type=int, default=10, help="Required accepted ABBA blocks (default: 10)")
    ap.add_argument("--samples", type=int, default=100, help="Samples per half-block (default: 100)")
    ap.add_argument("--json-out", help="Optional path to write JSON evaluation report")
    ap.add_argument("--enforce", action="store_true", help="Exit non-zero if final verdict is FAIL")
    args = ap.parse_args(argv)

    if args.selftest:
        return run_selftest()

    if not args.bench_bin or not args.contender:
        ap.error("--bench-bin and --contender are required unless --selftest is set")

    max_blocks = args.blocks + MAX_REJECTED_BLOCKS + 1
    runs: List[Dict[str, object]] = []
    raw0 = invoke_bench(args.bench_bin, args.contender, max_blocks, args.samples, args.variant)
    eval0 = eval_single_run(raw0["blocks"], args.threshold, required_blocks=args.blocks)
    eval0["checksum"] = raw0["checksum"]
    runs.append(eval0)

    rerun_verdicts: List[str] = []
    if eval0["verdict"] == "INCONCLUSIVE":
        for _ in range(2):
            raw = invoke_bench(args.bench_bin, args.contender, max_blocks, args.samples, args.variant)
            ev = eval_single_run(raw["blocks"], args.threshold, required_blocks=args.blocks)
            ev["checksum"] = raw["checksum"]
            runs.append(ev)
            rerun_verdicts.append(str(ev["verdict"]))
            if ev["verdict"] == "FAIL":
                break

    final_verdict = resolve_rerun_verdicts(str(eval0["verdict"]), rerun_verdicts)
    report = {
        "workload": args.workload,
        "variant": args.variant,
        "contender": args.contender,
        "threshold": args.threshold,
        "final_verdict": final_verdict,
        "runs": runs,
    }
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)

    last = runs[-1]
    gm = f"{last['geom_mean']:.4f}" if last["geom_mean"] is not None else "n/a"
    ci = (
        f"[{last['ci_lo']:.4f}, {last['ci_hi']:.4f}]"
        if last["ci_lo"] is not None and last["ci_hi"] is not None
        else "n/a"
    )
    thr = f"<= {args.threshold:.2f}" if args.threshold is not None else "Informational"
    print(f"| {args.label} vs {args.contender} | {gm} | {ci} | {thr} | {final_verdict} |")

    if args.enforce and final_verdict == "FAIL":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
