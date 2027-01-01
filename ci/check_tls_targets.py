#!/usr/bin/env python3
"""Source-parity verification for rarena-allocator's native TLS target_thread_local gate.

Parses the exact `cfg(...)` predicate directly from `rarena-allocator/src/arena/tls.rs`
between `// BEGIN_TLS_TARGET_CFG` and `// END_TLS_TARGET_CFG`, evaluates it across all
targets emitted by `rustc --print target-list` using `rustc -Z unstable-options --print cfg`,
asserts every admitted target advertises `target_thread_local`, and verifies mandatory
negative exclusions.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Sequence, Set, Tuple


MANDATORY_EXCLUDED_TARGETS: Tuple[str, ...] = (
    "x86_64-unknown-linux-gnux32",
    "i686-win7-windows-msvc",
    "wasm32-wali-linux-musl",
    "x86_64-pc-windows-gnu",
    "aarch64-linux-android",
    "x86_64-unknown-openbsd",
)


TOKEN_RE = re.compile(
    r'\s*(?:(?P<lparen>\()|(?P<rparen>\))|(?P<comma>,)|(?P<eq>=)|'
    r'"(?P<str>[^"]*)"|(?P<ident>[A-Za-z_][A-Za-z0-9_]*))'
)


def tokenize_cfg(expr: str) -> List[Tuple[str, str]]:
    tokens: List[Tuple[str, str]] = []
    pos = 0
    n = len(expr)
    while pos < n:
        m = TOKEN_RE.match(expr, pos)
        if not m:
            raise ValueError(f"Unexpected character in cfg expression at {pos}: {expr[pos:pos+30]!r}")
        pos = m.end()
        kind = m.lastgroup
        assert kind is not None
        tokens.append((kind, m.group(kind)))
    return tokens


class CfgParser:
    def __init__(self, tokens: Sequence[Tuple[str, str]]) -> None:
        self.tokens = tokens
        self.pos = 0

    def peek(self) -> Tuple[str, str] | None:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def consume(self, expected_kind: str | None = None) -> Tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise ValueError("Unexpected end of cfg expression")
        if expected_kind is not None and tok[0] != expected_kind:
            raise ValueError(f"Expected {expected_kind}, got {tok}")
        self.pos += 1
        return tok

    def parse_expr(self):
        kind, val = self.consume("ident")
        if self.peek() and self.peek()[0] == "lparen":
            self.consume("lparen")
            args = []
            while self.peek() and self.peek()[0] != "rparen":
                args.append(self.parse_expr())
                if self.peek() and self.peek()[0] == "comma":
                    self.consume("comma")
            self.consume("rparen")
            if val not in ("all", "any", "not"):
                raise ValueError(f"Unsupported cfg combinator: {val}")
            if val == "not" and len(args) != 1:
                raise ValueError(f"not(...) expects 1 argument, got {len(args)}")
            return (val, args)
        if self.peek() and self.peek()[0] == "eq":
            self.consume("eq")
            _, sval = self.consume("str")
            return ("kv", val, sval)
        return ("flag", val)


def eval_cfg(ast, flags: Set[str], kv: Dict[str, Set[str]], features: Set[str]) -> bool:
    op = ast[0]
    if op == "all":
        return all(eval_cfg(a, flags, kv, features) for a in ast[1])
    if op == "any":
        return any(eval_cfg(a, flags, kv, features) for a in ast[1])
    if op == "not":
        return not eval_cfg(ast[1][0], flags, kv, features)
    if op == "kv":
        _, k, v = ast
        if k == "feature":
            return v in features
        return v in kv.get(k, set())
    if op == "flag":
        return ast[1] in flags
    raise ValueError(f"Unknown AST node: {ast}")


def extract_tls_cfg_expr(
    source_text: str,
    start_marker: str = "// BEGIN_TLS_TARGET_CFG",
    end_marker: str = "// END_TLS_TARGET_CFG",
) -> str:
    s = source_text.find(start_marker)
    e = source_text.find(end_marker)
    if s == -1 or e == -1 or e <= s:
        raise ValueError(f"Missing {start_marker} .. {end_marker} block")
    block = source_text[s + len(start_marker) : e]
    # Strip line comments
    lines = []
    for line in block.splitlines():
        if "//" in line:
            line = line[: line.index("//")]
        lines.append(line)
    cleaned = "\n".join(lines).strip()
    m = re.search(r"#!?\s*\[\s*cfg\s*\((.*)\)\s*\]\s*$", cleaned, re.DOTALL)
    if not m:
        raise ValueError(f"Could not locate #[cfg(...)] / #![cfg(...)] in marker block:\n{cleaned}")
    return m.group(1).strip()


def parse_rustc_cfg_output(output: str) -> Tuple[Set[str], Dict[str, Set[str]]]:
    flags: Set[str] = set()
    kv: Dict[str, Set[str]] = {}
    for raw in output.splitlines():
        line = raw.strip()
        if not line:
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            k = k.strip()
            v = v.strip()
            if len(v) >= 2 and v[0] == '"' and v[-1] == '"':
                v = v[1:-1]
            kv.setdefault(k, set()).add(v)
        else:
            flags.add(line)
    return flags, kv


def run_selftest() -> int:
    sample = """
// BEGIN_TLS_TARGET_CFG
#![cfg(all(
    feature = "std",
    not(target_family = "wasm"),
    any(
        all(target_os = "linux", target_pointer_width = "64", any(target_env = "gnu", target_env = "musl"), any(target_arch = "x86_64", target_arch = "aarch64")),
        all(target_os = "windows", target_env = "msvc", target_vendor = "pc", target_arch = "x86_64"),
    )
))]
// END_TLS_TARGET_CFG
"""
    expr = extract_tls_cfg_expr(sample)
    parser = CfgParser(tokenize_cfg(expr))
    ast = parser.parse_expr()
    assert parser.peek() is None

    # Positive: x86_64-unknown-linux-gnu
    flags, kv = parse_rustc_cfg_output(
        'target_thread_local\ntarget_os="linux"\ntarget_pointer_width="64"\n'
        'target_env="gnu"\ntarget_arch="x86_64"\ntarget_family="unix"\n'
    )
    assert eval_cfg(ast, flags, kv, {"std"}) is True
    assert eval_cfg(ast, flags, kv, set()) is False

    # Negative: x86_64-unknown-linux-gnux32 (pointer width 32)
    flags_x32, kv_x32 = parse_rustc_cfg_output(
        'target_os="linux"\ntarget_pointer_width="32"\n'
        'target_env="gnu"\ntarget_arch="x86_64"\ntarget_family="unix"\n'
    )
    assert eval_cfg(ast, flags_x32, kv_x32, {"std"}) is False

    # Negative: wasm32-wali-linux-musl (target_family="wasm")
    flags_w, kv_w = parse_rustc_cfg_output(
        'target_os="linux"\ntarget_pointer_width="64"\n'
        'target_env="musl"\ntarget_arch="x86_64"\ntarget_family="wasm"\n'
    )
    assert eval_cfg(ast, flags_w, kv_w, {"std"}) is False

    # Negative: x86_64-pc-windows-gnu
    flags_wg, kv_wg = parse_rustc_cfg_output(
        'target_os="windows"\ntarget_env="gnu"\ntarget_vendor="pc"\ntarget_arch="x86_64"\n'
    )
    assert eval_cfg(ast, flags_wg, kv_wg, {"std"}) is False

    # Sync TLS gate marker extraction + 32-bit x86 Linux check
    sync_rs = pathlib.Path(__file__).resolve().parent.parent / "rarena-allocator/src/arena/sync.rs"
    sync_expr = extract_tls_cfg_expr(
        sync_rs.read_text(encoding="utf-8"),
        "// BEGIN_SYNC_TLS_TARGET_CFG",
        "// END_SYNC_TLS_TARGET_CFG",
    )
    sync_parser = CfgParser(tokenize_cfg(sync_expr))
    sync_ast = sync_parser.parse_expr()
    assert sync_parser.peek() is None
    flags_i686, kv_i686 = parse_rustc_cfg_output(
        'target_thread_local\ntarget_os="linux"\ntarget_pointer_width="32"\n'
        'target_env="gnu"\ntarget_arch="x86"\ntarget_family="unix"\ntarget_has_atomic="64"\n'
    )
    assert eval_cfg(sync_ast, flags_i686, kv_i686, {"std"}) is True
    assert eval_cfg(sync_ast, flags_x32, kv_x32, {"std"}) is False
    assert eval_cfg(sync_ast, flags_w, kv_w, {"std"}) is False
    assert eval_cfg(sync_ast, flags_wg, kv_wg, {"std"}) is False

    print("check_tls_targets.py selftest: OK")
    return 0


def verify_gate(
    label: str,
    ast,
    target_cfgs: Dict[str, Tuple[Set[str], Dict[str, Set[str]]]],
    *,
    require_atomic64: bool = False,
    mandatory_admitted: Sequence[str] = (),
) -> List[str]:
    admitted: List[str] = []
    missing_ttl: List[str] = []
    missing_a64: List[str] = []
    admitted_set: Set[str] = set()
    known_targets = set(target_cfgs.keys())

    for target, (flags, kv) in target_cfgs.items():
        if eval_cfg(ast, flags, kv, {"std"}):
            admitted.append(target)
            admitted_set.add(target)
            if "target_thread_local" not in flags:
                missing_ttl.append(target)
            if require_atomic64 and "64" not in kv.get("target_has_atomic", set()):
                missing_a64.append(target)

    admitted.sort()
    print(f"[{label}] admitted targets ({len(admitted)}/{len(target_cfgs)}):")
    for t in admitted:
        print(f"  - {t}")

    errors: List[str] = []
    if len(admitted) < 20:
        errors.append(f"[{label}] admitted target count unexpectedly small: {len(admitted)}")
    if missing_ttl:
        errors.append(f"[{label}] admitted targets lacking target_thread_local: {missing_ttl}")
    if missing_a64:
        errors.append(f"[{label}] admitted targets lacking target_has_atomic=\"64\": {missing_a64}")
    for excluded in MANDATORY_EXCLUDED_TARGETS:
        if excluded not in known_targets:
            print(f"[{label}] note: negative-exclusion target {excluded} not in rustc target-list")
        if excluded in admitted_set:
            errors.append(f"[{label}] mandatory excluded target was admitted: {excluded}")
    for req in mandatory_admitted:
        if req in known_targets and req not in admitted_set:
            errors.append(f"[{label}] mandatory target was NOT admitted: {req}")
    return errors


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Verify rarena arena::tls & arena::sync target_thread_local cfg gates")
    ap.add_argument(
        "--tls-rs",
        default="rarena-allocator/src/arena/tls.rs",
        help="Path to arena/tls.rs",
    )
    ap.add_argument(
        "--sync-rs",
        default=None,
        help="Optional path to arena/sync.rs to verify BEGIN_SYNC_TLS_TARGET_CFG gate",
    )
    ap.add_argument(
        "--rustc",
        default="rustc",
        help="rustc binary (typically nightly for -Z unstable-options --print cfg)",
    )
    ap.add_argument("--selftest", action="store_true", help="Run offline parser/evaluator selftests")
    args = ap.parse_args(argv)

    if args.selftest:
        return run_selftest()

    tls_path = pathlib.Path(args.tls_rs)
    expr = extract_tls_cfg_expr(tls_path.read_text(encoding="utf-8"))
    parser = CfgParser(tokenize_cfg(expr))
    ast = parser.parse_expr()
    if parser.peek() is not None:
        raise ValueError(f"Trailing tokens in tls.rs cfg expression: {parser.peek()}")

    sync_ast = None
    if args.sync_rs:
        sync_path = pathlib.Path(args.sync_rs)
        sync_expr = extract_tls_cfg_expr(
            sync_path.read_text(encoding="utf-8"),
            "// BEGIN_SYNC_TLS_TARGET_CFG",
            "// END_SYNC_TLS_TARGET_CFG",
        )
        sync_parser = CfgParser(tokenize_cfg(sync_expr))
        sync_ast = sync_parser.parse_expr()
        if sync_parser.peek() is not None:
            raise ValueError(f"Trailing tokens in sync.rs cfg expression: {sync_parser.peek()}")

    ver = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    print(f"compiler: {ver}")

    targets = [
        t.strip()
        for t in subprocess.check_output([args.rustc, "--print", "target-list"], text=True).splitlines()
        if t.strip()
    ]
    print(f"total targets scanned: {len(targets)}")

    target_cfgs: Dict[str, Tuple[Set[str], Dict[str, Set[str]]]] = {}
    for target in targets:
        proc = subprocess.run(
            [args.rustc, "-Z", "unstable-options", "--print", "cfg", "--target", target],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"rustc --print cfg failed for {target}: {proc.stderr.strip()}")
        target_cfgs[target] = parse_rustc_cfg_output(proc.stdout)

    errors = verify_gate("arena::tls", ast, target_cfgs)
    if sync_ast is not None:
        errors.extend(
            verify_gate(
                "arena::sync",
                sync_ast,
                target_cfgs,
                require_atomic64=True,
                mandatory_admitted=("i686-unknown-linux-gnu",),
            )
        )

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    print("check_tls_targets.py: PASS (0 admitted targets lacking target_thread_local)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
