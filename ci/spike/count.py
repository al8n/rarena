"""SPIKE: instructions, sizes and build time of the benches with today's arenas and with the composite.

Both trees have the same benches; only imports differ, so each function has the same callers in both.

Each tree has a target directory of its own. Cargo names the files of a workspace member after its path
inside the workspace, so in a common directory the second tree overwrites the binaries of the first.
"""
import hashlib
import os
import pathlib
import resource
import shutil
import subprocess
import sys
import time

sys.path.insert(0, 'ci')
sys.path.insert(0, 'ci/spike')
import check_nometrics_parity as parity
from swap import INNER, LOCAL, SYNC, swap

ROOT = pathlib.Path('.').resolve()
WORK = pathlib.Path(os.environ['RUNNER_TEMP']) / 'composite'
NEW = WORK / 'tree'
TREES = {'today': ROOT, 'new': NEW}
BENCHES = ['w1_slab', 'w2_churn', 'w3_epoch', 'w4_tlsf', 'w5_overaligned', 'w6_concurrent']
ROWS = [
  ('W1 slab', 'w1_slab', 'rarena_w1_freelist_hot_nometrics', '--callgrind-nometrics'),
  ('W1 slab, detailed', 'w1_slab', 'rarena_w1_freelist_hot_detailed', '--callgrind-detailed'),
  ('W1 bitmap', 'w1_slab', 'rarena_w1_bitmap_hot_nometrics', '--callgrind-bitmap-nometrics'),
  ('W1 bitmap, detailed', 'w1_slab', 'rarena_w1_bitmap_hot_detailed', '--callgrind-bitmap-detailed'),
  ('W1 hybrid', 'w1_slab', 'rarena_w1_hybrid_hot_nometrics', '--callgrind-hybrid-nometrics'),
  ('W1 hybrid, detailed', 'w1_slab', 'rarena_w1_hybrid_hot_detailed', '--callgrind-hybrid-detailed'),
  ('W1 thread-local', 'w1_slab', 'rarena_w1_tls_hybrid_hot_nometrics', '--callgrind-tls-nometrics'),
  ('W2 slab', 'w2_churn', 'rarena_w2_freelist_hot_nometrics', '--callgrind-nometrics'),
  ('W2 bitmap', 'w2_churn', 'rarena_w2_bitmap_hot_nometrics', '--callgrind-bitmap-nometrics'),
  ('W2 hybrid', 'w2_churn', 'rarena_w2_hybrid_hot_nometrics', '--callgrind-hybrid-nometrics'),
  ('W3 epoch', 'w3_epoch', 'rarena_w3_hot_nometrics', '--callgrind-nometrics'),
  ('W3 hybrid.epoch()', 'w3_epoch', 'rarena_w3_hybrid_hot_nometrics', '--callgrind-hybrid-nometrics'),
  ('W4 tlsf', 'w4_tlsf', 'rarena_w4_hot_nometrics', '--callgrind-nometrics'),
  ('W4 hybrid', 'w4_tlsf', 'rarena_w4_hybrid_hot_nometrics', '--callgrind-hybrid-nometrics'),
  ('W5 tlsf', 'w5_overaligned', 'rarena_w5_hot_nometrics', '--callgrind-nometrics'),
  ('W5 hybrid', 'w5_overaligned', 'rarena_w5_hybrid_hot_nometrics', '--callgrind-hybrid-nometrics'),
  ('W6 shared', 'w6_concurrent', 'rarena_w6_sync_hybrid_hot_nometrics', '--callgrind-nometrics'),
  ('W6 shared, detailed', 'w6_concurrent', 'rarena_w6_sync_hybrid_hot_detailed', '--callgrind-detailed'),
]


def build(side, bench):
  os.environ['CARGO_TARGET_DIR'] = str(WORK / f'target-{side}')
  try:
    return parity.build_bench(TREES[side], bench)
  except subprocess.CalledProcessError as err:
    print(err.stderr[-12000:], flush=True)
    return None


def timed(side, bench):
  """Rebuilds one bench whose dependencies are built. Returns wall and CPU seconds."""
  os.utime(TREES[side] / 'rarena-allocator/benches' / f'{bench}.rs')
  before, start = resource.getrusage(resource.RUSAGE_CHILDREN), time.monotonic()
  build(side, bench)
  after, end = resource.getrusage(resource.RUSAGE_CHILDREN), time.monotonic()
  return end - start, (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime)


def symbols(binary):
  return subprocess.check_output(['nm', str(binary)], text=True).splitlines()


def must_differ(bench, today, new, names=symbols):
  """Stops the job unless the two files are today's arenas and the composite."""
  if today is None or new is None:
    raise SystemExit(f'VOID: {bench} was not built on both sides: {today}, {new}')
  if pathlib.Path(today).resolve() == pathlib.Path(new).resolve():
    raise SystemExit(f'VOID: {bench} is one file on both sides: {today}')
  sums = [hashlib.sha256(pathlib.Path(b).read_bytes()).hexdigest() for b in (today, new)]
  if sums[0] == sums[1]:
    raise SystemExit(f'VOID: the two files of {bench} have the same content: {sums[0]}')
  # The prototype's modules are called `spike`. Its local backend is `Composite`, its shared one
  # `SharedInner` with the shard `SharedShard`. Today's arenas have none of these names.
  mark = ('SharedInner', 'SharedShard') if bench.startswith('w6') else ('Composite',)
  only = [[n for n in names(b) if 'spike' in n and any(m in n for m in mark)] for b in (today, new)]
  if only[0] or not only[1]:
    print('names with `spike` in the new file:', *[n for n in names(new) if 'spike' in n][:8], sep='\n  ')
    raise SystemExit(f'VOID: {bench}: {len(only[0])} symbols of the prototype in today\'s file, {len(only[1])} in the new one')
  print(f'{bench}: {sums[0][:12]} {today}\n{"":{len(bench)}}  {sums[1][:12]} {new}, {len(only[1])} symbols like {only[1][0].split()[-1][:150]}', flush=True)


def main():
  shutil.rmtree(WORK, ignore_errors=True)
  shutil.copytree(ROOT, NEW, ignore=shutil.ignore_patterns('target', '.git'))
  for bench in BENCHES:
    swap(NEW / 'rarena-allocator/benches' / f'{bench}.rs', LOCAL + INNER + SYNC)
  bins = {(t, b): build(t, b) for b in BENCHES for t in TREES}

  print('\n=== BUILD TIME of each bench, seconds (wall, CPU)', flush=True)
  total = {'today': [0.0, 0.0], 'new': [0.0, 0.0]}
  for bench in BENCHES:
    line = f'{bench:16}'
    for t in TREES:
      if bins[t, bench]:
        wall, cpu = timed(t, bench)
        total[t][0] += wall
        total[t][1] += cpu
        line += f'  {t} {wall:6.1f} {cpu:6.1f}'
    print(line, flush=True)
  print(f"{'together':16}  today {total['today'][0]:6.1f} {total['today'][1]:6.1f}  new {total['new'][0]:6.1f} {total['new'][1]:6.1f}")

  print('\n=== THE TWO FILES of each bench', flush=True)
  for bench in BENCHES:
    must_differ(bench, bins['today', bench], bins['new', bench])

  lines, dearer = [], []
  for name, bench, symbol, flag in ROWS:
    count = {}
    for t in ('today', 'new'):
      if bins[t, bench]:
        try:
          count[t] = parity.run_callgrind(bins[t, bench], symbol, flag, WORK / f'{t}-{symbol}.out')
        except Exception as err:
          print(f'{name}, {t}: {err}')
    if len(count) == 2:
      ratio = count['new'] / count['today']
      lines.append(f"{name:22} today {count['today']:>10,}  composite {count['new']:>10,}  {count['new'] - count['today']:>+8,}  {ratio:.4f}")
      if abs(ratio - 1) > 0.001:
        dearer.append((name, symbol))
    else:
      lines.append(f'{name:22} {count}')
  print('\n=== INSTRUCTIONS\n' + '\n'.join(lines), flush=True)
  for name, symbol in dearer:
    print(f'\n=== WHERE IT DIFFERS: {name} (first today, then the composite)')
    for t in ('today', 'new'):
      own = parity.parse_callgrind_self_ir(WORK / f'{t}-{symbol}.out')
      for fn, ir in sorted(own.items(), key=lambda kv: -kv[1])[:8]:
        print(f'  {t:6} {ir:>10,}  {fn[:200]}')
  print('\n=== SIZES')
  for bench, flag in (('w1_slab', '--print-nometrics-size'), ('w1_slab', '--print-bitmap-nometrics-size'),
                      ('w1_slab', '--print-hybrid-nometrics-size'), ('w3_epoch', '--print-nometrics-size'),
                      ('w4_tlsf', '--print-nometrics-size')):
    if bins['today', bench] and bins['new', bench]:
      print(bench, flag, parity.measure_size(bins['today', bench], flag), parity.measure_size(bins['new', bench], flag))
  print('\n=== BINARIES, bytes of text')
  for bench in BENCHES:
    if bins['today', bench] and bins['new', bench]:
      text = [subprocess.check_output(['size', str(bins[t, bench])], text=True).splitlines()[1].split()[0] for t in ('today', 'new')]
      print(bench, *text)


main()
