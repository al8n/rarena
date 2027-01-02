#!/usr/bin/env python3
"""Run `cargo miri test` targets in parallel across all available CPU cores.

Usage:
  python3 -B ci/miri_run.py --selftest
  python3 -B ci/miri_run.py --package rarena-allocator --target <triple> \\
    [--label <name>] [--no-default-features] [--features <csv>] \\
    [--test-threads <N>] [--seeds <csv>] [--require-each] \\
    --spec <target-spec> [--spec <target-spec> ...]

Target specs:
  lib                       unit tests in `--lib`
  lib:filter=<pat>          unit tests in `--lib` matching `<pat>`
  <name>                    integration test binary `--test <name>`
  <name>:filter=<pat>       integration test binary filtered by `<pat>`
  <name>:skip=<pat>         integration test binary skipping `<pat>`

Compiles all requested targets once with `--no-run`, lists every test in each
spec via `-- --list --format terse`, executes batches in parallel across
`os.cpu_count()` workers (fanning out across `--seeds` when given), and
verifies that every listed test ran with zero failures.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import math
import os
import re
import subprocess
import sys
import time

ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")
RUNNING_RE = re.compile(r"^running (\d+) tests?$", re.MULTILINE)
RESULT_RE = re.compile(
    r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored;",
    re.MULTILINE,
)

# Heaviest test binaries first (Longest Processing Time scheduling).
DEFAULT_HEAVY_ORDER: tuple[str, ...] = (
    "arena_room",
    "arena_threads",
    "lib",
    "arena_composite",
    "arena_footprint",
    "arena_reentry",
    "arena_sync",
    "arena_tlsf",
    "arena_zero_on_free",
    "arena_local",
    "arena_slab",
    "segment_slice",
)

HEAVY_INTEGRATION_BINARIES = frozenset(
    name for name in DEFAULT_HEAVY_ORDER if name != "lib"
)

# Slowest individual tests, scheduled first as single-test batches so they
# start at t=0 on separate cores and never sit in a serial straggler tail.
PRIORITY_TESTS: tuple[tuple[str, str], ...] = (
    (
        "lib",
        "arena::sync::drawers::tests::bursts::a_page_of_each_tier_hands_out_each_slot_once",
    ),
    ("arena_composite", "composite_four_arenas_allocator_contract_matrix"),
    ("arena_footprint", "a_reset_overwrites_forgotten_blocks"),
    ("arena_room", "epoch_view_serves_from_single_granules::shared_hybrid"),
    ("arena_threads", "all_drawers_together_have_an_eighth_of_the_arena"),
    ("arena_reentry", "an_arena_without_a_fallback_asks_nobody_for_memory"),
    ("arena_threads", "a_drawer_sends_the_blocks_of_every_size_home"),
    ("arena_room", "composite_serves_beside_survivors::shared_hybrid"),
    ("arena_room", "composite_serves_beside_survivors::shared_slab_tlsf"),
    ("arena_threads", "a_slot_comes_back_whole_and_empty"),
)


@dataclass(frozen=True)
class Spec:
    binary: str
    bin_flags: tuple[str, ...]
    list_filters: tuple[str, ...]
    label: str


def parse_spec(raw: str) -> Spec:
    if not raw or raw.startswith("-"):
        raise ValueError(f"invalid spec: {raw!r}")
    if ":" in raw:
        name, mod = raw.split(":", 1)
        if "=" not in mod:
            raise ValueError(f"invalid spec modifier in {raw!r}")
        kind, pattern = mod.split("=", 1)
        if not name or name.startswith("-"):
            raise ValueError(f"invalid target name in {raw!r}")
        if not pattern or pattern.startswith("-"):
            raise ValueError(f"invalid filter pattern in {raw!r}")
        if kind == "filter":
            list_filters = (pattern,)
            label = f"{name} ({pattern})"
        elif kind == "skip":
            list_filters = ("--skip", pattern)
            label = f"{name} (skip={pattern})"
        else:
            raise ValueError(f"unknown spec modifier {kind!r} in {raw!r}")
    else:
        name = raw
        list_filters = ()
        label = name

    bin_flags = ("--lib",) if name == "lib" else ("--test", name)
    return Spec(
        binary=name,
        bin_flags=bin_flags,
        list_filters=list_filters,
        label=label,
    )


def parse_seeds(raw: str | None) -> list[str | None]:
    if raw is None:
        return [None]
    seeds: list[str] = []
    seen: set[str] = set()
    for part in raw.split(","):
        token = part.strip()
        if not token or not token.isdigit():
            raise ValueError(f"invalid seed {token!r} in {raw!r}")
        if token in seen:
            raise ValueError(f"duplicate seed {token!r} in {raw!r}")
        seen.add(token)
        seeds.append(token)
    if not seeds:
        raise ValueError("empty --seeds list")
    return list(seeds)


def parse_terse_list(stdout: str) -> list[str]:
    clean = ANSI_RE.sub("", stdout)
    tests: list[str] = []
    for line in clean.splitlines():
        if line.endswith(": test"):
            tests.append(line[: -len(": test")])
    tests.sort()
    if len(tests) != len(set(tests)):
        raise ValueError("duplicate test names in --list output")
    return tests


def parse_batch_output(stdout: str, expected_count: int) -> tuple[int, int]:
    """Return (passed, ignored) or raise ValueError on any count/status mismatch."""
    clean = ANSI_RE.sub("", stdout)
    running_matches = RUNNING_RE.findall(clean)
    if len(running_matches) != 1:
        raise ValueError(
            f"expected 1 'running N test(s)' line, found {len(running_matches)}"
        )
    running = int(running_matches[0])
    if running != expected_count:
        raise ValueError(f"expected running {expected_count} test(s), got {running}")

    result_matches = RESULT_RE.findall(clean)
    if len(result_matches) != 1:
        raise ValueError(
            f"expected 1 'test result:' line, found {len(result_matches)}"
        )
    status, passed_s, failed_s, ignored_s = result_matches[0]
    passed, failed, ignored = int(passed_s), int(failed_s), int(ignored_s)
    if status != "ok" or failed != 0:
        raise ValueError(f"test result reported status={status} failed={failed}")
    if passed + ignored != expected_count:
        raise ValueError(
            f"expected passed+ignored == {expected_count}, got {passed}+{ignored}"
        )
    return passed, ignored


def is_heavy_spec(spec: Spec) -> bool:
    if spec.binary in HEAVY_INTEGRATION_BINARIES:
        return True
    return spec.binary == "lib" and spec.list_filters == ("arena::",)


def chunk_tests(spec: Spec, tests: list[str], workers: int) -> list[list[str]]:
    """Split one spec's remaining tests into balanced batches for the pool."""
    n = len(tests)
    if n == 0:
        return []
    if is_heavy_spec(spec):
        if n <= 8:
            size = 1
        elif n <= 24:
            size = 2
        else:
            size = max(2, min(4, math.ceil(n / (workers * 3))))
    else:
        if n <= 4:
            size = 1
        else:
            size = max(2, min(12, math.ceil(n / (workers * 3))))
    return [tests[i : i + size] for i in range(0, n, size)]


def order_specs(specs: list[Spec], heavy_order: tuple[str, ...]) -> list[Spec]:
    rank = {name: idx for idx, name in enumerate(heavy_order)}
    return sorted(
        specs,
        key=lambda spec: (
            (0, rank[spec.binary], spec.label)
            if spec.binary in rank
            else (1, 0, spec.label)
        ),
    )


def build_work_items(
    specs: list[Spec],
    listed_by_label: dict[str, list[str]],
    seeds: list[str | None],
    workers: int,
) -> list[tuple[Spec, str | None, list[str]]]:
    """Schedule priority tests first across all specs, then LPT-ordered batches."""
    work_items: list[tuple[Spec, str | None, list[str]]] = []
    scheduled_by_label: dict[str, set[str]] = {spec.label: set() for spec in specs}
    listed_sets: dict[str, set[str]] = {
        spec.label: set(listed_by_label[spec.label]) for spec in specs
    }

    for prio_bin, prio_test in PRIORITY_TESTS:
        for spec in specs:
            if spec.binary != prio_bin:
                continue
            if (
                prio_test in listed_sets[spec.label]
                and prio_test not in scheduled_by_label[spec.label]
            ):
                scheduled_by_label[spec.label].add(prio_test)
                for seed in seeds:
                    work_items.append((spec, seed, [prio_test]))

    for spec in specs:
        remaining = [
            t
            for t in listed_by_label[spec.label]
            if t not in scheduled_by_label[spec.label]
        ]
        for batch in chunk_tests(spec, remaining, workers):
            for seed in seeds:
                work_items.append((spec, seed, batch))

    # Verify exact 1-to-1 coverage for every (spec, seed) before running.
    counts: dict[tuple[str, str | None], list[str]] = {
        (spec.label, seed): [] for spec in specs for seed in seeds
    }
    for spec, seed, batch in work_items:
        counts[(spec.label, seed)].extend(batch)
    for spec in specs:
        expected = listed_by_label[spec.label]
        for seed in seeds:
            actual = counts[(spec.label, seed)]
            if len(actual) != len(expected) or set(actual) != set(expected):
                raise RuntimeError(
                    f"internal scheduling mismatch for {spec.label} (seed={seed})"
                )
    return work_items


def build_cargo_cmd(
    package: str,
    target: str,
    no_default_features: bool,
    features: str | None,
    extra: list[str],
) -> list[str]:
    cmd = ["cargo", "miri", "test", "-p", package, "--target", target]
    if no_default_features:
        cmd.append("--no-default-features")
    if features:
        cmd.extend(["--features", features])
    cmd.extend(extra)
    return cmd


def build_batch_env(
    seed: str | None, base_env: dict[str, str] | None = None
) -> dict[str, str] | None:
    if seed is None:
        return None
    env = dict(os.environ if base_env is None else base_env)
    base_flags = env.get("MIRIFLAGS", "").strip()
    if "-Zmiri-seed=" in base_flags:
        raise ValueError(
            "MIRIFLAGS already contains -Zmiri-seed= while --seeds was passed"
        )
    env["MIRIFLAGS"] = f"{base_flags} -Zmiri-seed={seed}".strip()
    return env


def list_spec_tests(
    package: str,
    target: str,
    no_default_features: bool,
    features: str | None,
    spec: Spec,
) -> tuple[str, list[str]]:
    cmd = build_cargo_cmd(
        package,
        target,
        no_default_features,
        features,
        [*spec.bin_flags, "--", "--list", "--format", "terse", *spec.list_filters],
    )
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"listing tests for {spec.label} failed (exit {proc.returncode}):\n"
            f"{proc.stdout}{proc.stderr}"
        )
    return spec.label, parse_terse_list(proc.stdout)


def run_batch(
    package: str,
    target: str,
    no_default_features: bool,
    features: str | None,
    test_threads: int | None,
    spec: Spec,
    seed: str | None,
    batch: list[str],
) -> tuple[Spec, str | None, list[str], int, int, float, str | None]:
    t0 = time.monotonic()
    libtest_args = ["--exact"]
    if test_threads is not None:
        libtest_args.append(f"--test-threads={test_threads}")
    libtest_args.extend(batch)
    cmd = build_cargo_cmd(
        package,
        target,
        no_default_features,
        features,
        [*spec.bin_flags, "--", *libtest_args],
    )
    env = build_batch_env(seed)
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env)
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        return (
            spec,
            seed,
            batch,
            0,
            0,
            elapsed,
            f"exit {proc.returncode}\n{proc.stdout}{proc.stderr}",
        )
    try:
        passed, ignored = parse_batch_output(proc.stdout, len(batch))
    except ValueError as err:
        return (
            spec,
            seed,
            batch,
            0,
            0,
            elapsed,
            f"verification error: {err}\n{proc.stdout}{proc.stderr}",
        )
    return spec, seed, batch, passed, ignored, elapsed, None


def run_suite(args: argparse.Namespace) -> int:
    workers = args.workers if args.workers is not None else (os.cpu_count() or 1)
    workers = max(1, workers)
    if args.test_threads is not None and args.test_threads < 1:
        raise ValueError("--test-threads must be >= 1")

    specs = [parse_spec(raw) for raw in args.spec]
    labels = [spec.label for spec in specs]
    if len(labels) != len(set(labels)):
        raise ValueError("duplicate --spec entries")
    specs = order_specs(specs, DEFAULT_HEAVY_ORDER)
    seeds = parse_seeds(args.seeds)
    if seeds != [None]:
        # Validate MIRIFLAGS before compiling.
        build_batch_env(seeds[0])

    pass_label = args.label or args.package
    t_start = time.monotonic()
    seed_desc = f" seeds={','.join(s for s in seeds if s is not None)}" if seeds != [None] else ""
    print(
        f"miri_run: [{pass_label}] package={args.package} target={args.target} "
        f"specs={len(specs)} workers={workers}{seed_desc}",
        flush=True,
    )

    # Pre-compile every unique target binary once before spawning parallel workers.
    compile_flags: list[str] = []
    seen_bins: set[tuple[str, ...]] = set()
    for spec in specs:
        if spec.bin_flags not in seen_bins:
            seen_bins.add(spec.bin_flags)
            compile_flags.extend(spec.bin_flags)
    compile_cmd = build_cargo_cmd(
        args.package,
        args.target,
        args.no_default_features,
        args.features,
        [*compile_flags, "--no-run"],
    )
    proc = subprocess.run(compile_cmd)
    if proc.returncode != 0:
        print(
            f"::error::pre-compile failed (exit {proc.returncode}): {' '.join(compile_cmd)}",
            file=sys.stderr,
        )
        return 1

    # List tests in every spec in parallel.
    listed_by_label: dict[str, list[str]] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(
                list_spec_tests,
                args.package,
                args.target,
                args.no_default_features,
                args.features,
                spec,
            )
            for spec in specs
        ]
        for fut in as_completed(futs):
            label, tests = fut.result()
            listed_by_label[label] = tests

    unique_listed = sum(len(t) for t in listed_by_label.values())
    total_expected = unique_listed * len(seeds)
    print(
        f"miri_run: [{pass_label}] discovered {unique_listed} test(s) across "
        f"{len(specs)} spec(s) (expected runs={total_expected})",
        flush=True,
    )
    if total_expected == 0:
        print(f"::error::miri_run [{pass_label}] discovered 0 tests", file=sys.stderr)
        return 1

    work_items = build_work_items(specs, listed_by_label, seeds, workers)
    print(
        f"miri_run: [{pass_label}] scheduled {len(work_items)} batch(es) "
        f"across {workers} worker(s)",
        flush=True,
    )

    passed_by_key: dict[tuple[str, str | None], int] = {
        (spec.label, seed): 0 for spec in specs for seed in seeds
    }
    ignored_by_key: dict[tuple[str, str | None], int] = {
        (spec.label, seed): 0 for spec in specs for seed in seeds
    }
    failures: list[tuple[Spec, str | None, list[str], str]] = []

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(
                run_batch,
                args.package,
                args.target,
                args.no_default_features,
                args.features,
                args.test_threads,
                spec,
                seed,
                batch,
            )
            for spec, seed, batch in work_items
        ]
        for fut in as_completed(futs):
            spec, seed, batch, passed, ignored, elapsed, err = fut.result()
            tag = f"{spec.label} [seed={seed}]" if seed is not None else spec.label
            if err is not None:
                failures.append((spec, seed, batch, err))
                print(
                    f"[FAIL] {tag} ({len(batch)} test(s), {elapsed:.1f}s): {', '.join(batch)}",
                    flush=True,
                )
            else:
                passed_by_key[(spec.label, seed)] += passed
                ignored_by_key[(spec.label, seed)] += ignored
                detail = ""
                if len(batch) == 1:
                    detail = f": {batch[0]}"
                elif elapsed >= 30.0:
                    detail = f": {', '.join(batch)}"
                print(
                    f"[ok]   {tag} ({passed} passed, {ignored} ignored, {elapsed:.1f}s){detail}",
                    flush=True,
                )

    total_elapsed = time.monotonic() - t_start
    print(f"\n=== miri_run summary ({pass_label}, {args.target}, {total_elapsed:.1f}s) ===")
    verification_errors: list[str] = []
    total_passed = 0
    total_ignored = 0
    for spec in specs:
        exp = len(listed_by_label[spec.label])
        for seed in seeds:
            p = passed_by_key[(spec.label, seed)]
            i = ignored_by_key[(spec.label, seed)]
            total_passed += p
            total_ignored += i
            tag = f"{spec.label} [seed={seed}]" if seed is not None else spec.label
            print(f"  {tag}: {p} passed, {i} ignored (expected {exp})")
            if not failures and p + i != exp:
                verification_errors.append(f"{tag}: ran {p + i} tests, expected {exp}")
            if args.require_each and not failures and p < 1:
                verification_errors.append(
                    f"{tag}: passed 0 tests (--require-each requires >= 1)"
                )

    if not failures and total_passed + total_ignored != total_expected:
        verification_errors.append(
            f"total ran {total_passed + total_ignored} tests, expected {total_expected}"
        )
    if not failures and total_passed < 1:
        verification_errors.append("total passed tests is 0")

    if failures:
        print(f"\n=== {len(failures)} failing batch(es) ===", file=sys.stderr)
        for spec, seed, batch, err in failures:
            tag = f"{spec.label} [seed={seed}]" if seed is not None else spec.label
            print(f"\n--- FAIL {tag}: {', '.join(batch)} ---\n{err}", file=sys.stderr)
        return 1

    if verification_errors:
        for msg in verification_errors:
            print(f"::error::miri_run verification failed: {msg}", file=sys.stderr)
        return 1

    print(
        f"miri_run: ok ({pass_label}: {total_passed} passed, {total_ignored} ignored, "
        f"expected {total_expected} in {total_elapsed:.1f}s)"
    )
    return 0


def selftest() -> int:
    # 1. Spec parsing handles plain, filter (including ::), skip, and rejects malformed specs.
    s_lib = parse_spec("lib:filter=arena::")
    assert s_lib.binary == "lib" and s_lib.bin_flags == ("--lib",)
    assert s_lib.list_filters == ("arena::",)
    s_skip = parse_spec("arena_local:skip=external_slice")
    assert s_skip.binary == "arena_local" and s_skip.bin_flags == ("--test", "arena_local")
    assert s_skip.list_filters == ("--skip", "external_slice")
    s_plain = parse_spec("arena_room")
    assert s_plain.binary == "arena_room" and s_plain.list_filters == ()
    for bad_spec in ("", "--lib", "lib:bad=x", "lib:filter=", "lib:skip=-flag", "lib:nocol"):
        try:
            parse_spec(bad_spec)
            raise AssertionError(f"expected ValueError for spec {bad_spec!r}")
        except ValueError:
            pass

    # 2. Seed parsing and MIRIFLAGS env construction.
    assert parse_seeds(None) == [None]
    assert parse_seeds("0,1,42") == ["0", "1", "42"]
    for bad_seeds in ("", "0,0", "abc", "-1"):
        try:
            parse_seeds(bad_seeds)
            raise AssertionError(f"expected ValueError for seeds {bad_seeds!r}")
        except ValueError:
            pass
    env = build_batch_env("42", {"MIRIFLAGS": "-Zmiri-strict-provenance"})
    assert env is not None and env["MIRIFLAGS"] == "-Zmiri-strict-provenance -Zmiri-seed=42"
    try:
        build_batch_env("1", {"MIRIFLAGS": "-Zmiri-seed=0"})
        raise AssertionError("expected ValueError when MIRIFLAGS already sets -Zmiri-seed=")
    except ValueError:
        pass

    # 3. Terse list parsing ignores benchmarks, sorts, and rejects duplicates.
    parsed = parse_terse_list("b::two: test\na::one: test\nc::bench: benchmark\n")
    assert parsed == ["a::one", "b::two"], parsed
    try:
        parse_terse_list("x: test\nx: test\n")
        raise AssertionError("expected ValueError on duplicate test name")
    except ValueError:
        pass

    # 4. Batch output verification catches status and count mismatches.
    assert parse_batch_output(
        "running 2 tests\ntest result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 5 filtered out;\n",
        2,
    ) == (2, 0)
    assert parse_batch_output(
        "running 1 test\ntest result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 5 filtered out;\n",
        1,
    ) == (0, 1)
    for bad in (
        "running 2 tests\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n",
        "running 2 tests\ntest result: FAILED. 1 passed; 1 failed; 0 ignored;\n",
        "running 0 tests\ntest result: ok. 0 passed; 0 failed; 0 ignored;\n",
    ):
        try:
            parse_batch_output(bad, 2)
            raise AssertionError(f"expected ValueError for: {bad!r}")
        except ValueError:
            pass

    # 5. Global LPT scheduling puts priority tests first across specs and preserves all tests.
    specs = order_specs(
        [
            parse_spec("arena_tls"),
            parse_spec("lib:filter=arena::"),
            parse_spec("arena_room"),
            parse_spec("arena_composite:skip=external_slice"),
        ],
        DEFAULT_HEAVY_ORDER,
    )
    assert [s.binary for s in specs] == ["arena_room", "lib", "arena_composite", "arena_tls"]
    listed = {
        "arena_room": sorted(
            [
                "epoch_view_serves_from_single_granules::shared_hybrid",
                "composite_serves_beside_survivors::shared_hybrid",
                *(f"room_{i}" for i in range(40)),
            ]
        ),
        "lib (arena::)": sorted(
            [
                "arena::sync::drawers::tests::bursts::a_page_of_each_tier_hands_out_each_slot_once",
                *(f"arena::t_{i}" for i in range(15)),
            ]
        ),
        "arena_composite (skip=external_slice)": sorted(
            [
                "composite_four_arenas_allocator_contract_matrix",
                "other_comp_1",
                "other_comp_2",
            ]
        ),
        "arena_tls": [f"tls_{i}" for i in range(6)],
    }
    work = build_work_items(specs, listed, [None], workers=4)
    assert work[0][2] == [
        "arena::sync::drawers::tests::bursts::a_page_of_each_tier_hands_out_each_slot_once"
    ]
    assert work[1][2] == ["composite_four_arenas_allocator_contract_matrix"]
    assert work[2][2] == ["epoch_view_serves_from_single_granules::shared_hybrid"]
    assert work[3][2] == ["composite_serves_beside_survivors::shared_hybrid"]

    # 6. Multi-seed fan-out covers every (spec, seed, test) exactly once.
    seed_specs = [parse_spec("arena_local:filter=external_slice"), parse_spec("arena_sync:filter=external_slice")]
    seed_listed = {
        "arena_local (external_slice)": ["external_slice_a", "external_slice_b"],
        "arena_sync (external_slice)": ["external_slice_sync"],
    }
    seed_work = build_work_items(seed_specs, seed_listed, ["0", "1", "42"], workers=4)
    assert len(seed_work) == 9, len(seed_work)  # 3 tests * 3 seeds at size=1

    # 7. Unfiltered segment `lib` (304 fast tests) uses larger batches than heavy `lib:filter=arena::`.
    segment_lib = parse_spec("lib")
    assert not is_heavy_spec(segment_lib)
    assert is_heavy_spec(parse_spec("lib:filter=arena::"))
    segment_batches = chunk_tests(segment_lib, [f"o_{i}" for i in range(304)], workers=4)
    assert max(len(b) for b in segment_batches) == 12
    assert sum(len(b) for b in segment_batches) == 304

    print("miri_run selftest: all checks passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--package", default="rarena-allocator")
    parser.add_argument("--target")
    parser.add_argument("--label")
    parser.add_argument("--no-default-features", action="store_true")
    parser.add_argument("--features")
    parser.add_argument("--test-threads", type=int)
    parser.add_argument("--seeds")
    parser.add_argument("--workers", type=int)
    parser.add_argument("--require-each", action="store_true")
    parser.add_argument("--spec", action="append", default=[])
    args = parser.parse_args()

    if args.selftest:
        return selftest()
    if not args.target:
        parser.error("--target is required")
    if not args.spec:
        parser.error("at least one --spec is required")
    return run_suite(args)


if __name__ == "__main__":
    sys.exit(main())
