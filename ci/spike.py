"""SPIKE: callgrind numbers of today's arenas beside the composite, same trace, same binary."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, "ci")
from check_nometrics_parity import build_bench, run_callgrind

ROOT = pathlib.Path(".").resolve()
ROWS = [
    ("W1 slab", "w1_slab", "rarena_w1_freelist_hot_nometrics", "--callgrind-nometrics", "spike_w1_slab", "--spike-slab"),
    ("W1 bitmap", "w1_slab", "rarena_w1_bitmap_hot_nometrics", "--callgrind-bitmap-nometrics", "spike_w1_bitmap", "--spike-bitmap"),
    ("W1 hybrid", "w1_slab", "rarena_w1_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", "spike_w1_hybrid", "--spike-hybrid"),
    ("W1 hybrid detailed", "w1_slab", "rarena_w1_hybrid_hot_detailed", "--callgrind-hybrid-detailed", "spike_w1_hybrid_detailed", "--spike-hybrid-detailed"),
    ("W2 slab", "w2_churn", "rarena_w2_freelist_hot_nometrics", "--callgrind-nometrics", "spike_w2_slab", "--spike-slab"),
    ("W2 hybrid", "w2_churn", "rarena_w2_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", "spike_w2_hybrid", "--spike-hybrid"),
    ("W3 epoch", "w3_epoch", "rarena_w3_hot_nometrics", "--callgrind-nometrics", "spike_w3_epoch", "--spike-epoch"),
    ("W3 hybrid.epoch()", "w3_epoch", "rarena_w3_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", "spike_w3_hybrid", "--spike-hybrid"),
    ("W4 tlsf", "w4_tlsf", "rarena_w4_hot_nometrics", "--callgrind-nometrics", "spike_w4_tlsf", "--spike-tlsf"),
    ("W4 hybrid", "w4_tlsf", "rarena_w4_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", "spike_w4_hybrid", "--spike-hybrid"),
    ("W5 tlsf", "w5_overaligned", "rarena_w5_hot_nometrics", "--callgrind-nometrics", "spike_w5_tlsf", "--spike-tlsf"),
    ("W5 hybrid", "w5_overaligned", "rarena_w5_hybrid_hot_nometrics", "--callgrind-hybrid-nometrics", "spike_w5_hybrid", "--spike-hybrid"),
]
bins = {}
out = pathlib.Path(tempfile.mkdtemp())
lines = []
for name, bench, a, af, b, bf in ROWS:
    if bench not in bins:
        try:
            bins[bench] = build_bench(ROOT, bench)
        except subprocess.CalledProcessError as e:
            print(e.stderr[-6000:])
            raise
    today = run_callgrind(bins[bench], a, af, out / "a.out")
    spike = run_callgrind(bins[bench], b, bf, out / "b.out")
    lines.append(f"{name:22} today {today:>10,}  composite {spike:>10,}  {spike / today:.4f}")
print("\n".join(["=== INSTRUCTIONS"] + lines))
