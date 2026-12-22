"""SPIKE: puts the composite in the place of today's arenas by changing nothing but imports.

swap.py FILE NAME...   takes each NAME out of `use rarena_allocator::mem::{...}` and imports it from the prototype.
"""
import pathlib
import re
import sys

LOCAL = ['LocalSlabArena', 'LocalTlsfArena', 'LocalEpochArena', 'LocalHybridArena', 'LocalHybridRef']
INNER = ['LocalSlabInner', 'LocalTlsfInner', 'LocalEpochInner', 'LocalHybridInner']
SYNC = ['SyncSlabArena', 'SyncTlsfArena', 'SyncEpochArena', 'SyncSlabTlsfArena', 'SyncTlsfEpochArena',
        'SyncSlabEpochArena', 'SyncHybridArena', 'SyncHybridArenaHandle']
USE = re.compile(r'(?m)^(?P<i> *)use rarena_allocator::mem::\{(?P<body>(?:[^{}]|\{[^{}]*\})*)\};')


def items(body):
  out, depth, cur = [], 0, ''
  for c in body:
    if c == ',' and depth == 0:
      out.append(cur.strip())
      cur = ''
      continue
    depth += {'{': 1, '}': -1}.get(c, 0)
    cur += c
  out.append(cur.strip())
  return [i for i in out if i]


def swap(path, names):
  path = pathlib.Path(path)
  moved = []

  def one(m):
    have = items(m['body'])
    gone = [i for i in have if i in names]
    if not gone:
      return m[0]
    moved.extend(gone)
    keep = [i for i in have if i not in names]
    out = f"{m['i']}use rarena_allocator::mem::{{{', '.join(keep)}}};\n" if keep else ''
    return out + f"{m['i']}use rarena_allocator::mem::spike::bridge::{{{', '.join(gone)}}};"

  path.write_text(USE.sub(one, path.read_text()))
  assert moved, f'nothing to swap in {path}'
  print(f'swapped in {path}: {", ".join(moved)}')


if __name__ == '__main__':
  groups = {'LOCAL': LOCAL, 'INNER': INNER, 'SYNC': SYNC}
  swap(sys.argv[1], [n for a in sys.argv[2:] for n in groups.get(a, [a])])
