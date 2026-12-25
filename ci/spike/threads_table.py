"""threads_table.py <file...>: the tables of the spike, and what the bars say.

Bars, from the brief: in the warm rows a geometric mean of at most 1.00 against mimalloc and jemalloc each, and
no row above 1.05. When growing, p99.9 below both."""
import math, statistics, sys
from collections import defaultdict

OTHERS = ['mimalloc3', 'jemalloc']
steady, ratio, grow, held, fill = {}, {}, defaultdict(list), defaultdict(list), {}
for path in sys.argv[1:]:
    for line in open(path):
        p = line.strip().split(',')
        if p[0] == 'steady':
            steady[tuple(p[1:5])] = float(p[5])
        elif p[0] == 'ratio':
            ratio[tuple(p[1:6])] = float(p[6])
        elif p[0] == 'held':
            held[p[3]].append((int(p[4]), int(p[5])))
        elif p[0] == 'fill':
            fill[(int(p[1]), int(p[2]), p[3])] = float(p[4])
        elif p[0] == 'grow':
            grow[(p[1], p[2], p[3])].append([float(x) for x in p[4:9]])

rows = list(dict.fromkeys(k[:3] for k in steady))
names = list(dict.fromkeys(k[3] for k in steady))
print('### Warm and steady, ns for a free and an allocation of one thread\n')
print('| threads, table, frees |' + ''.join(f' {n} |' for n in names))
print('|---|' + '---:|' * len(names))
for r in rows:
    print(f'| {r[0]}, {r[1]}, {r[2]} |' + ''.join(f' {steady[r + (n,)]:.1f} |' for n in names))
for other in OTHERS:
    print(f'\n### Time against {other}, medians of the ratios of each round\n')
    print('| threads, table, frees |' + ''.join(f' {n} |' for n in names if n != other))
    print('|---|' + '---:|' * (len(names) - 1))
    for r in rows:
        print(f'| {r[0]}, {r[1]}, {r[2]} |' + ''.join(f' {ratio[r + (n, other)]:.3f} |' for n in names if n != other))
    mean = {n: math.exp(sum(math.log(ratio[r + (n, other)]) for r in rows) / len(rows)) for n in names}
    worst = {n: max(ratio[r + (n, other)] for r in rows) for n in names}
    print('| **geometric mean** |' + ''.join(f' **{mean[n]:.3f}** |' for n in names if n != other))
    print('| **worst row** |' + ''.join(f' {worst[n]:.3f} |' for n in names if n != other))
    print('| bar: mean at most 1.00, no row above 1.05 |' + ''.join(
        f' {"holds" if mean[n] <= 1 and worst[n] <= 1.05 else "fails"} |' for n in names if n != other))
if held:
    print('\n### What the drawers of a thread hold after a row, in KiB\n\n| target | mean over the rows | most in a row | limit |\n|---|---:|---:|---:|')
    for n, v in held.items():
        print(f'| {n} | {statistics.mean(h for h, _ in v) / 1024:.0f} | {max(h for h, _ in v) / 1024:.0f} | {v[0][1] / 1024:.0f} |')
if fill:
    ways = list(dict.fromkeys(k[2] for k in fill))
    print('\n### Bytes that the program has at the first refusal, of those that the arena has for blocks\n')
    print('| threads, MiB |' + ''.join(f' {n} |' for n in ways)); print('|---|' + '---:|' * len(ways))
    for t, m in dict.fromkeys(k[:2] for k in fill):
        print(f'| {t}, {m} |' + ''.join(f' {fill[(t, m, n)]:.1%} |' for n in ways))
if grow:
    print('\n### Growing from empty: one allocation in ns, medians over the processes\n')
    for threads, what in dict.fromkeys((k[0], k[2]) for k in grow):
        text = 'the allocation alone' if what == 'alone' else 'with the first write to both ends of the block'
        print(f'\n{threads} threads, {text}\n')
        print('| target | p50 | p99 | p99.9 | longest | mean |\n|---|---:|---:|---:|---:|---:|')
        middle = {}
        for (t, name, w), runs in grow.items():
            if (t, w) == (threads, what):
                middle[name] = [statistics.median(c) for c in zip(*runs)]
                print(f'| {name} |' + ''.join(f' {x:.1f} |' for x in middle[name]))
        least = min(middle[o][2] for o in OTHERS if o in middle)
        print('\nbar, p99.9 below both: ' + ', '.join(
            f'{n} {"holds" if m[2] < least else "fails"}' for n, m in middle.items() if n not in OTHERS))
