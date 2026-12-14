**ID**: `036-multi-version-compat` · **Created**: 2026-12-12 · **Status**: Draft · **Decider**: vjeux · **Owner**: multi-version · **Builds on**: spec 001, spec 002, spec 006, spec 016, spec 035

# Multi-version Lean API compatibility (v4.33–v4.37)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Active Lean 4 math, AI-for-math, and programming-language verification projects span multiple minor Lean releases (`v4.33`–`v4.37`, including `openai/math` on `v4.34.1`, `google/anneal`/`Strata`/`LNSym`/`NoCompiler`/`lasm`/`lean-wasm`/`grh-lean` on `v4.35.0`, `Mathlib`/`Aeneas`/`Veil`/`Cedar`/`Iris` on `v4.36.0`, and `cslib` on `v4.37.0-rc2`). slean MUST support API compatibility across Lean `v4.33` through `v4.37` from one single `main` codebase using compile-time version features (`lean_4_33`..`lean_4_37`, default `lean_4_36`), with zero runtime branching overhead on hot paths and zero regressions on `v4.36.0`.

## Terms

- **Target minor**: one of `4.33`, `4.34`, `4.35`, `4.36` (default), or `4.37` (targeting final `v4.37.0`, tracking `v4.37.0-rc2` until release). Point releases within a minor (`4.33.0`/`4.33.1`, `4.34.0`/`4.34.1`) have zero layout or C-ABI breaks and share their minor's build.
- **Version adapter**: a small, dedicated module encapsulating representation, wire-format, or C-ABI differences between target minors so `#[cfg]` blocks are not scattered across call sites.

## Requirements

- **FR1 — Single codebase, compile-time version selection.** One `main` branch MUST build for any supported target minor via mutually exclusive Cargo features (`lean_4_33`, `lean_4_34`, `lean_4_35`, `lean_4_36`, `lean_4_37`; default `lean_4_36`). Selecting a version MUST incur zero runtime overhead on hot paths and MUST NOT regress default `v4.36.0` compatibility, startup, or benchmarks (spec 001, spec 004).
- **FR2 — Version-parameterized generation and builds.** `cargo xtask abi-gen` and `cargo xtask slean` MUST accept `--lean-version <version>` (defaulting to `4.36.0`) so `lean-types`, `lean-calls`, and toolchain builds target that release's `.olean`/`.ir` files and `Init`/`Std` libraries cleanly.
- **FR3 — Version-independent shared core.** Core infrastructure crates (`slean-cli`, `slean-driver`, `slean-build`, `slean-db`, `slean-term`, `slean-kernel`, `slean-kernel-lean`, `slean-olean`, `slean-ndjson`, `slean-ir`, `slean-sat`, `slean-cadical`, `slean-rt-core`) MUST remain shared verbatim across all target minors, using only small `#[cfg]` C-ABI shims (the ~15 colliding `LEAN_EXPORT` signatures) and explicit version config flags (e.g. `.olean` v2/v3/v4, `Expr.app` hash formula, kernel flags).
- **FR4 — Isolated version adapters for core layout and wire breaks.** Core Lean/Lake representation changes across `v4.33`–`v4.37` (`EnvironmentHeader`, `ConstMap` `SMap`/`ConstTrie`, `DiscrTree.Trie`, `Core.Context`, `MetavarContext`, `MonadOptions`, `Lake.BuildStore`, `.ilean` v5/v6, `lake-manifest.json` 1.2/1.3) MUST be isolated behind thin version-adapter modules rather than duplicating porting crates or scattering raw `#[cfg]` checks across hundreds of call sites.
- **FR5 — Verified per-minor compatibility (four-layer test suite & phased rollout).** Each supported minor version MUST be verified across four complementary layers, respecting `spec 004` FR2 / DEC-6's ≤ 5-minute per-commit merge gate:
  1. **Layer 1 (per-commit merge gate, ≤ 5 min):** cross-version compile gate (`cargo check --workspace --no-default-features --features lean_4_3X`) for every active minor plus fast Rust unit tests and targeted `tests/lean/compat/v4_33..v4_37/` breaking-change regression tests.
  2. **Layer 2 (targeted breaking-change regression suite):** explicit positive-controlled Lean + Rust tests under `tests/lean/compat/v4_33..v4_37/` covering every major observable break in the `v4.33`–`v4.37` audit (all 15 C-ABI shims, `.olean` v2/v3/v4 + `Expr.app` hash, `.ilean` v5/v6, `lake-manifest.json` 1.2/1.3, every core layout adapter `EnvironmentHeader`/`ConstMap`/`DiscrTree.Trie`/`Core.Context`/`MetavarContext`/`MonadOptions`/`Lake.BuildStore`, kernel rules `reduce_native`/`Prop` eta/`WellFounded.fix` axioms, and syntax/stdlib breaks `docComment`/`rwa`/`mvcgen`/`vcgen`/`String.data`/`BitVec` shift theorems/`Json.parse` duplicate keys).
  3. **Layer 3 (post-merge / milestone full upstream Lean test suite):** `cargo xtask oracle lean-tests --lean-version <V>` (~4,200–4,600 tests per minor) diffed against stock `leanprover/lean4:v4.3X`.
  4. **Layer 4 (post-merge / milestone flagship corpora, `corpus/v4.3X-*.json`):** Milestone 1 (`v4.35.0`: `google/anneal`, `strata-org/Strata`, `leanprover/LNSym`, `nocompiler-dev/NoCompiler`, `Millillion/lasm`, `T-Brick/lean-wasm`, `lsernau/grh-lean`); Milestone 2 (`v4.37.0`: `v4.37.0-rc2` → final `v4.37.0`, `leanprover/cslib`, Mathlib `v4.37`); Milestone 3 (`v4.34.1`: `openai/math` `EffectiveABC`, `BasisResearch/ship-your-interpreter`; `v4.33.1`: Lean tests + Mathlib slice).
- **FR6 — Versioned release packaging.** `cargo xtask release build` (spec 035) MUST package any supported minor version cleanly under `v<lean-version>-slean.<major>.<minor>.<patch>` (e.g. `v4.35.0-slean.1.0.0`, `v4.37.0-slean.1.0.0`).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `parse_minor_variants`; `capability_flags_match_minor`; `conditional_macros_agree_with_consts`; `cargo check --workspace --no-default-features --features lean_4_35` alongside default `v4.36.0` | unit, CI |
| FR2 | `xtask abi-gen` (with `--lean-version 4.35.0`); `cargo xtask slean --lean-version 4.35.0` | integration |
| FR3 | `decl_info_decodes_v435_unboxed_and_v436_boxed`; `run_init_entry_points_match_the_target_lean` (slean-ir capi: `lean_run_init` without its world argument and `lean_mark_non_native_module` from v4.37); `runtime_version_consts_match_selected_minor`; `string_data_roundtrip_utf8`; `c_abi_string_shims_match_target_version`; TODO: unit tests covering `.olean` v4, `Expr.app` v4.37 hash, and v4.37 C-ABI shim signatures | unit |
| FR4 | `local_decl_kind_distinguishes_impl_detail_from_hygienic`; TODO: additional adapter unit tests for `ConstMap` (`v4.37`), `DiscrTree.Trie`, `MetavarContext`, `Lake.BuildStore` | unit |
| FR5 | `tests/lean/compat/v4_35/` (8 breaking-change regression tests, 8/8 rc=0 byte-identical; `is_def_eq_i_transparency.lean`: `isDefEqI` checks at `.instances` on <= v4.35, `.implicit` from v4.36); `cargo xtask oracle lean-tests --lean-version 4.35.0` (4,107/4,212 strict, 4,165/4,212 functional); `corpus/v4.35-tier1.json` (`google/anneal` `trusted/lean` 36/36 pass, 33/36 byte-identical); TODO: `v4.37`, `v4.34`, `v4.33` | integration, corpus |
| FR6 | `cargo xtask release build --tag v4.35.0-slean.X.Y.Z` (paths synced in `xtask/src/stdlib.rs` and `xtask/src/release.rs`); TODO: `cargo xtask release verify` on a non-4.36 minor archive | integration |

## Decision log

### DEC-1 — Single codebase with compile-time version features (v4.33–v4.37)

vjeux, Dec 12: "I want to have API compatibility with versions from 43 to 47. Can you have an agent find the list of all the breaking changes that are observable by version. Be meticulous." → "can we have a single codebase that works for all the versions without too much overhead both in terms of performance and maintainance?" → "Can you have a lane to work on the compatibility". Why: our mechanical audit across all 8 git tags (`v4.33.0`–`v4.37.0-rc2`) found 0 `lean.h` struct layout breaks and ~90% shared core crates, but 154 `lean-types` ABI layout breaks, 15 same-name C ABI ownership/signature collisions (`lean_string_to_utf8`, `lean_expr_mk_data`, `lean_compacted_region_*`, `lean_io_process_child_kill`), and `v4.37`'s `.olean` v4 + `Expr.app` hash change — ruling out runtime field-offset adapters in one flat binary. Compile-time Cargo version features (`lean_4_33`..`lean_4_37`) plus version-parameterized `abi-gen` and thin version-adapter modules give zero runtime overhead, keep one `main` branch so every perf/security/kernel improvement ships to all versions at once, and roll out cleanly in order of live ecosystem impact (`v4.35.0` → `v4.37.0` → `v4.34.1` → `v4.33.1`). Rejected: runtime field-offset adapters (cannot resolve same-name C ABI collisions or avoid hot-path overhead); five separate forks/branches (duplicates every core fix). Dec 12, 2026.

### DEC-2 — Four-layer multi-version test suite under the 5-minute merge-gate ceiling

vjeux, Dec 12: confirmed exhaustive compatibility testing across `v4.33`–`v4.37` AND established the ≤ 5-minute per-commit merge-gate ceiling (`spec 004` FR2, DEC-6). Why: running ~4,500 upstream Lean tests × 5 versions (~22,500 tests) on every commit would destroy landing throughput, while skipping breaking-change tests risks silent rot across versions. Splitting verification into fast per-commit gates (cross-version `cargo check` + unit tests + `tests/lean/compat/v4_33..v4_37/`) and continuous post-merge / milestone exhaustive runs (`oracle lean-tests --lean-version <V>` + `corpus/v4.3X-*.json`) delivers both fast commits and exhaustive per-version proof. Dec 12, 2026.

### DEC-3 — Versioned `target/lean-abi/<minor>/` generated ABI with zero git churn

Default `v4.36.0` keeps its checked-in generated files (`crates/lean-types/src/gen/`, `crates/lean-glue/src/`, `crates/lean-calls/src/`, `crates/*/src/gen/`) completely untouched in `main`. Non-4.36 builds generate into gitignored `target/lean-abi/<minor>/` via `cargo xtask abi-gen --lean-version <V>` and route through `slean-version`'s compile-time macros (`lean_types_abi_mods!`, `lean_glue_abi_mods!`, `lean_calls_abi_mods!`, `abi_leaf_mod!`). Why: checking in 5 copies of `lean-types` (~23 MB / 2,609 files each) would bloat git by >100 MB and conflict continuously with other lanes; overwriting `crates/lean-types/src/gen/` in place would dirty `git status` and break `cargo xtask gen-check`. Using `default = []` on `slean-version` (with 0 selected = `v4.36.0` and >1 selected = `compile_error!`) avoids needing `default-features = false` on dependency edges across 68 crates. Dec 12, 2026.
