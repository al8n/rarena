"""Says which functions of an LLVM module may unwind, and why `no_panic` proofs fail.

A function truly may unwind if it reaches, through calls that are not `nounwind`, an external function
that is not `nounwind` or an indirect call. A function that LLVM left without `nounwind` although it does
not truly unwind is a limit of the inference, not a panic.
"""
import collections
import re
import sys

NAME = r'(?:"(?:[^"\\]|\\.)*"|[-\w$.]+)'
DEFINE = re.compile(r'^(define|declare)\b.*?@(' + NAME + r')\(')
CALLEE = re.compile(r'([@%])(' + NAME + r')\(')
CALL = re.compile(r'^\s+(?:%\S+ = )?(?:(?:tail|musttail|notail) )?(call|invoke)\b')
GROUP = re.compile(r'^attributes #(\d+) = \{(.*)\}')
SITE = re.compile(r'\)\s*#(\d+)')


class Fn:
  def __init__(self, name, defined, group):
    self.name, self.defined, self.group = name, defined, group
    self.calls, self.resume, self.pads, self.size = [], False, 0, 0


def parse(path):
  fns, groups, pretty = {}, {}, {}
  cur, comment = None, None
  for line in open(path, encoding='utf-8', errors='replace'):
    if cur is None:
      m = GROUP.match(line)
      if m:
        groups[m.group(1)] = set(re.findall(r'(?<!["\w-])[a-z]\w*(?!["\w=-])', m.group(2)))
        continue
      if line.startswith('; '):
        if not line.startswith(('; Function Attrs', '; ModuleID')):
          comment = line[2:].strip()
        continue
      m = DEFINE.match(line)
      if m:
        g = re.findall(r'#(\d+)', line[m.end():])
        fn = Fn(m.group(2), m.group(1) == 'define', g[-1] if g else None)
        fns[fn.name] = fn
        if comment:
          pretty[fn.name] = comment
        if fn.defined:
          cur = fn
      comment = None
      continue
    if line.startswith('}'):
      cur = None
      continue
    cur.size += 1
    s = line.strip()
    if s.startswith('resume '):
      cur.resume = True
    elif ' = landingpad ' in line or s.startswith('landingpad '):
      cur.pads += 1
    m = CALL.match(line)
    if m:
      rest = line[m.end():]
      c = CALLEE.search(rest)
      asm = re.search(r'\basm\b', rest[:c.start()] if c else rest)
      g = SITE.findall(rest)
      callee = None if asm or not c or c.group(1) == '%' else c.group(2)
      cur.calls.append((m.group(1), 'asm' if asm else callee, g[-1] if g else None))
  return fns, groups, pretty


def main():
  path = sys.argv[1]
  watch = sys.argv[2:] or ['exercise_']
  fns, groups, pretty = parse(path)

  def quiet(group):
    return group is not None and 'nounwind' in groups.get(group, ())

  def show(name):
    n = pretty.get(name, name) if name else '<indirect>'
    n = re.sub(r'rarena_allocator::mem::', '', n)
    return n if len(n) < 230 else n[:227] + '...'

  # Least fixpoint of "truly may unwind", with the first reason as a parent link.
  why, work = {}, collections.deque()
  callers = collections.defaultdict(list)
  for fn in fns.values():
    if not fn.defined or quiet(fn.group):
      continue
    for kind, callee, site in fn.calls:
      if callee == 'asm' or quiet(site):
        continue
      if callee is None:
        if fn.name not in why:
          why[fn.name] = None
          work.append(fn.name)
        continue
      if callee.startswith('llvm.') or callee.startswith('"llvm.'):
        continue
      target = fns.get(callee)
      if target is None or quiet(target.group):
        continue
      if not target.defined:
        if fn.name not in why:
          why[fn.name] = callee
          work.append(fn.name)
      else:
        callers[callee].append(fn.name)
  while work:
    f = work.popleft()
    for c in callers[f]:
      if c not in why:
        why[c] = f
        work.append(c)

  def trail(name):
    out = [name]
    while out[-1] in why and why[out[-1]] is not None and len(out) < 12:
      out.append(why[out[-1]])
    return out

  proofs = [f for f in fns.values() if f.defined and any(w in pretty.get(f.name, f.name) for w in watch)]
  bad = 0
  for f in sorted(proofs, key=lambda f: pretty.get(f.name, f.name)):
    trigger = any(c and 'ERROR[no-panic]' in c for _, c, _ in f.calls)
    if not trigger and quiet(f.group) or not trigger and '{closure' not in show(f.name):
      continue
    if trigger:
      bad += 1
    print(f'\n### {show(f.name)}: {f.size} lines, {f.pads} landing pads,',
          'PROOF FAILS' if trigger else 'closure without nounwind')
    if f.name in why:
      print('  truly may unwind:')
      for n in trail(f.name)[1:]:
        print('   ->', show(n))
    else:
      print('  cannot unwind, the inference gave up. What it still counts:')
      seen = set()

      def blame(fn, depth):
        for kind, callee, site in fn.calls:
          if callee in (None, 'asm') or quiet(site) or callee in seen:
            continue
          t = fns.get(callee)
          if t is None or not t.defined or quiet(t.group) or callee.startswith('llvm.'):
            continue
          seen.add(callee)
          print('  ' + '  ' * depth, f'{kind} {show(callee)} [{t.size} lines, {t.pads} pads, resume={t.resume}]')
          if depth < 8:
            blame(t, depth + 1)

      blame(f, 1)
  missed = [f for f in fns.values() if f.defined and not quiet(f.group) and f.name not in why]
  print(f'\n{bad} proofs fail. {len(why)} functions truly may unwind, {len(missed)} more lack nounwind without a reason.')
  for f in sorted(missed, key=lambda f: show(f.name)):
    if 'exercise_' not in pretty.get(f.name, ''):
      print('  missed:', show(f.name), f'[{f.size} lines, {f.pads} pads, resume={f.resume}]')


main()
