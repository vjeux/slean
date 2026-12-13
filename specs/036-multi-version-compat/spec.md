**ID**: `036-multi-version-compat` · **Created**: 2026-12-12 · **Status**: Draft · **Decider**: vjeux · **Owner**: multi-version · **Builds on**: spec 001, spec 002, spec 006, spec 016, spec 035

# Multi-version Lean API compatibility (v4.33–v4.37)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Active Lean 4 math, AI-for-math, and programming-language verification projects span multiple minor Lean releases (`v4.33`–`v4.37`, including `openai/math` on `v4.34.1`, `Strata`/`LNSym`/`NoCompiler`/`lasm`/`lean-wasm`/`grh-lean` on `v4.35.0`, `Mathlib`/`Aeneas`/`Veil`/`Cedar`/`Iris` on `v4.36.0`, and `cslib` on `v4.37.0-rc2`). slean MUST support API compatibility across Lean `v4.33` through `v4.37` from one single `main` codebase using compile-time version features (`lean_4_33`..`lean_4_37`, default `lean_4_36`), with zero runtime branching overhead on hot paths and zero regressions on `v4.36.0`.

## Terms

- **Target minor**: one of `4.33`, `4.34`, `4.35`, `4.36` (default), or `4.37` (targeting final `v4.37.0`, tracking `v4.37.0-rc2` until release). Point releases within a minor (`4.33.0`/`4.33.1`, `4.34.0`/`4.34.1`) have zero layout or C-ABI breaks and share their minor's build.
- **Version adapter**: a small, dedicated module encapsulating representation, wire-format, or C-ABI differences between target minors so `#[cfg]` blocks are not scattered across call sites.

## Requirements

- **FR1 — Single codebase, compile-time version selection.** One `main` branch MUST build for any supported target minor via mutually exclusive Cargo features (`lean_4_33`, `lean_4_34`, `lean_4_35`, `lean_4_36`, `lean_4_37`; default `lean_4_36`). Selecting a version MUST incur zero runtime overhead on hot paths and MUST NOT regress default `v4.36.0` compatibility, startup, or benchmarks (spec 001, spec 004).
- **FR2 — Version-parameterized generation and builds.** `cargo xtask abi-gen` and `cargo xtask slean` MUST accept `--lean-version <version>` (defaulting to `4.36.0`) so `lean-types`, `lean-calls`, and toolchain builds target that release's `.olean`/`.ir` files and `Init`/`Std` libraries cleanly.
- **FR3 — Version-independent shared core.** Core infrastructure crates (`slean-cli`, `slean-driver`, `slean-build`, `slean-db`, `slean-term`, `slean-kernel`, `slean-kernel-lean`, `slean-olean`, `slean-ndjson`, `slean-ir`, `slean-sat`, `slean-cadical`, `slean-rt-core`) MUST remain shared verbatim across all target minors, using only small `#[cfg]` C-ABI shims (the ~15 colliding `LEAN_EXPORT` signatures) and explicit version config flags (e.g. `.olean` v2/v3/v4, `Expr.app` hash formula, kernel flags).
- **FR4 — Isolated version adapters for core layout and wire breaks.** Core Lean/Lake representation changes across `v4.33`–`v4.37` (`EnvironmentHeader`, `ConstMap` `SMap`/`ConstTrie`, `DiscrTree.Trie`, `Core.Context`, `MetavarContext`, `MonadOptions`, `Lake.BuildStore`, `.ilean` v5/v6, `lake-manifest.json` 1.2/1.3) MUST be isolated behind thin version-adapter modules rather than duplicating porting crates or scattering raw `#[cfg]` checks across hundreds of call sites.
- **FR5 — Verified per-minor compatibility (phased rollout).** Each supported minor version MUST pass smoke tests, its target release's Lean test suite (or documented parity baseline), and real-world flagship projects pinned to that release:
  1. **Milestone 1 (`v4.35.0`):** `v4.35.0` Lean tests + flagship `v4.35.0` projects (`strata-org/Strata`, `leanprover/LNSym`, `nocompiler-dev/NoCompiler`, `lsernau/grh-lean`).
  2. **Milestone 2 (`v4.37.0`):** `v4.37.0-rc2` (then final `v4.37.0`) Lean tests + `leanprover/cslib`.
  3. **Milestone 3 (`v4.34.1` and `v4.33.1`):** `v4.34.1` (`openai/math` `EffectiveABC`, `BasisResearch/ship-your-interpreter`) and `v4.33.1` Lean tests.
- **FR6 — Versioned release packaging.** `cargo xtask release build` (spec 035) MUST package any supported minor version cleanly under `v<lean-version>-slean.<major>.<minor>.<patch>` (e.g. `v4.35.0-slean.1.0.0`, `v4.37.0-slean.1.0.0`).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO: `cargo check --workspace --no-default-features --features lean_4_35` (and `4_37`, `4_34`, `4_33`) alongside default `v4.36.0` landing gate | CI |
| FR2 | TODO: `cargo xtask abi-gen --lean-version 4.35.0` and `cargo xtask slean --lean-version 4.35.0` smoke checks | integration |
| FR3 | TODO: unit tests covering `.olean` v2/v3/v4, `Expr.app` v4.36 vs v4.37 hash, and C-ABI shim signatures | unit |
| FR4 | TODO: adapter unit tests for `EnvironmentHeader`, `ConstMap`, `DiscrTree.Trie`, `Core.Context`, `MetavarContext`, `Lake.BuildStore` | unit |
| FR5 | TODO: `oracle lean-tests` and corpus checks per minor version (`v4.35.0`, `v4.37.0`, `v4.34.1`, `v4.33.1`) | corpus |
| FR6 | TODO: `cargo xtask release verify` on a non-4.36 minor archive | integration |

## Decision log

### DEC-1 — Single codebase with compile-time version features (v4.33–v4.37)

vjeux, Dec 12: "I want to have API compatibility with versions from 43 to 47. Can you have an agent find the list of all the breaking changes that are observable by version. Be meticulous." → "can we have a single codebase that works for all the versions without too much overhead both in terms of performance and maintainance?" → "Can you have a lane to work on the compatibility". Why: our mechanical audit across all 8 git tags (`v4.33.0`–`v4.37.0-rc2`) found 0 `lean.h` struct layout breaks and ~90% shared core crates, but 154 `lean-types` ABI layout breaks, 15 same-name C ABI ownership/signature collisions (`lean_string_to_utf8`, `lean_expr_mk_data`, `lean_compacted_region_*`, `lean_io_process_child_kill`), and `v4.37`'s `.olean` v4 + `Expr.app` hash change — ruling out runtime field-offset adapters in one flat binary. Compile-time Cargo version features (`lean_4_33`..`lean_4_37`) plus version-parameterized `abi-gen` and thin version-adapter modules give zero runtime overhead, keep one `main` branch so every perf/security/kernel improvement ships to all versions at once, and roll out cleanly in order of live ecosystem impact (`v4.35.0` → `v4.37.0` → `v4.34.1` → `v4.33.1`). Rejected: runtime field-offset adapters (cannot resolve same-name C ABI collisions or avoid hot-path overhead); five separate forks/branches (duplicates every core fix). Dec 12, 2026.
