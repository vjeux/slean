# Plan

Target: Lean v4.36.0 (lean4 tag `v4.36.0`, Mathlib tag `v4.36.0`). Move to v4.37.0 when it is released.

Work is split into tracks. Each track owns its crates and has milestones. The reference Lean is the oracle for every milestone that claims compatibility.

## Wave 1 (the starting tracks and their milestones)

### Kernel: `slean-term`, `slean-ndjson`, `slean-kernel`, `slean-kernel-lean`, `slean check`
- **K1.** Correct verdicts on every Lean Kernel Arena test. Accepts all 20 lean-bench exports and the arena's Mathlib export.
- **K2.** Faster than every arena checker on the Mathlib export and the lean-bench exports, in both instructions and wall time. A 19-minute `decide`-heavy proof checks in under 20 s.
- **K3.** The kernel the elaborator calls: a faithful port of Lean's C++ kernel over Lean objects (crate `slean-kernel-lean`), with identical allocations, deterministic timeouts and exceptions, cross-checked call by call. The slean-term kernel stays slean's fast checker for exports, .olean files and builds.

### Runtime: `slean-rt`
- **R1.** Object model, allocator, reference counting, closures, thunks, arrays, strings, Nat/Int bignums and basic IO, binary-compatible with Lean v4.36.0's `lean.h`. Small programs compiled by Lean link against slean-rt and run correctly.
- **R2.** Tasks, promises and threads; full IO; compacted regions (.olean data); share-common. Lean's whole standard library and frontend linked on slean-rt.
- **R3.** Heap images: snapshot an object graph, such as a fully imported environment, and map it back instantly.

### Frontend: `slean-frontend`, `slean-cli`, `slean-leanobj`
- **F1.** An inventory of every C/C++ function that Lean v4.36.0's Lean code relies on, with an owner for each. A Rust-driven build that compiles Lean's generated C against slean's `lean.h`.
- **F2.** `slean` elaborates lean-bench's core programs and Lean's own test suite with output identical to Lean v4.36.0.
- **F3.** `slean` builds Mathlib v4.36.0 with exports identical to Lean v4.36.0.
- Then: the porting framework (P0) and the frontend's share of the port (below).

### IR: `slean-ir`
- **I1.** IR loader and interpreter, replacing Lean's C++ interpreter, passing Lean's interpreter tests.
- **I2.** Native compilation of IR (Cranelift), cached per platform, so Mathlib's tactics and initializers run natively.

### Olean and database: `slean-olean`, `slean-db`
- **O1.** Decode every .olean of Lean v4.36.0 and Mathlib v4.36.0 into `slean-term`, with declarations identical to `leanexport`'s output.
- **O2.** `slean check --olean` re-verifies all of Mathlib from its .olean files with `slean-kernel`, in parallel.
- **O3.** A knowledge database for Mathlib that opens in under 100 ms, with lazy lookups and prebuilt indexes; it becomes the frontend's import path.

### Oracle: `slean-oracle`, `xtask`, CI
- **Q1.** `cargo xtask oracle <corpus>` runs Lean v4.36.0 and slean on a corpus and diffs messages and per-declaration exports. The corpora are Lean's test suite, lean-bench, Mathlib, a GRH formalization and the kernel arena. Fast GitHub Actions CI.
- **Q2.** Per-commit performance tracking (instruction counts) against Lean v4.36.0, published in the repository.

### Incremental build: `slean-build`
A real incremental compiler. The unit of work is a declaration, not a file. Work is redone only when something it actually read has changed, and results are shared across machines. For comparison, Lean today restarts elaboration at the first changed command of an edited file, and Lake rebuilds a file whenever its source or an imported public .olean changes.
- **B0.** INCREMENTAL.md, the design, agreed with the frontend, olean/db and kernel tracks (the read hooks live in their code). It covers:
  - the queries: header, commands, statements, bodies, kernel checks, code generation
  - what each query records as read: constants (interface or body), extension entries through keyed lookups, options, syntax and macro tables, and the order of what it saw
  - fingerprints and early cutoff
  - results that don't depend on source positions
  - the on-disk store in slean-db
  - what has to be deterministic
- **B1.** `slean build`: Lake-compatible builds of a package and its dependencies, with early cutoff on public interfaces. It runs the reference `lean` per file at first, then slean's frontend. A no-op rebuild of Mathlib takes under 1 s.
- **B2.** Declaration-level incremental elaboration on slean's frontend:
  - editing a proof re-elaborates and re-checks only that proof
  - editing a statement or an exposed definition re-runs only the declarations that read it, in any file
  - an incremental build always produces exactly what a clean build produces; the oracle replays random edit sequences and compares
- **B3.** A persistent, shared cache: proofs and check results keyed by content hash, shared across machines. Statements-first scheduling across cores and machines.
- **B4.** A resident server: the command line, the editor (through Lean's language server protocol, for the VS Code extension) and CI share one engine and its warm caches.

### Elaborator core: `slean-meta` (started in week 1)
Rust implementations of the elaborator's hot paths behind Lean's own API:
- whnf and definitional equality
- type class resolution
- discrimination trees
- simp rewriting

Two modes:
- **Default mode is exact.** Same results as Lean v4.36.0, including heartbeats, which count Lean allocations and change search results through sub-budgets. A replacement keeps Lean's algorithm and control flow. It may change the data representation, and it charges heartbeats exactly where Lean's version allocates, cross-checked call by call.
- **Fast mode is opt-in.** Algorithmic improvements: sharing-aware traversals, stuck problems that wake only when a variable they wait on is assigned, caches that skip work. The oracle measures it on Lean's tests, lean-bench, grh-compact and Mathlib. A change becomes a candidate for the default once its results are identical on all of them.

Milestones:
- **E0.** Profile and design (ELABORATOR.md).
- **E1.** First replacements in default mode, with measured speedups.
- **E2.** The main hot paths replaced, and the first fast-mode wins.

## The Rust port (done)

The whole implementation moves to Rust, not just Lean's C++ half: parser, elaborator (`Lean.Elab`), `Lean.Meta`, tactics, compiler (LCNF, IR, code generation), Lake, server, pretty printer. `Init` and `Std`, the library people import, stay Lean, as does user and Mathlib code (tactics, macros, elaborators, `#eval`, `lakefile.lean`), compiled and run by slean and calling the Rust implementation through Lean's API. The declarations of `Init` and `Std` stay Lean (the library everything is proved against); the executable code of their hot functions moves to Rust by symbol replacement (runtime track, after R3, profiled on Mathlib's metaprograms once native compilation works), keeping observable behavior and outcome parity with the oracle. [PORTING.md](PORTING.md) has the inventory, the order and how a port plugs in.

How: [PORT-DESIGN.md](PORT-DESIGN.md) ([spec 002](specs/002-port-structure/spec.md)); it superseded the first method, which swapped modules by hand on Lean's compiled calling convention. In short:
- Faithful port on Lean's object model. Layouts and symbols that remaining compiled Lean code touches stay fixed, found by IR scans. Messages, traces, answer order and heartbeat limits stay observable. Rust-native data only where it never escapes to Lean code.
- One crate per subsystem, one Rust file per Lean file, one function per definition. Generated views, module skeletons, symbol forms and registration data. A hand-written monad runtime.
- Results-only checks: smoke runs while writing; Lean's tests and lean-bench before landing; Mathlib nightly.
- Order by profile share (type classes and the unifier, then `simp`, then the elaborator and tactics), each subsystem optimized right after it's ported.

It finished when Lean's compiled implementation left the binary: `main` builds all-Rust (Gate 0 below; spec 002 FR28 and DEC-13).

Owners (ten agents, spec 006 DEC-4):
- oracle: test infrastructure and measurement, the lander, the hourly reports.
- olean/db: core vocabulary, `Lean.Data` containers, environment, extensions, import path, .olean writer, lean-derive (every derived instance).
- compiler-ir: `Lean.Compiler.IR` and the other non-LCNF `Lean.Compiler` modules, the builtin registry and startup code. Its ports of the LCNF impure phase and C emitter (`ToImpure`, `ToImpureType`, `ExplicitBoxing`, `ExplicitRC`, `CoalesceRC`, `InferBorrow`, `PropagateBorrow`, `ResetReuse`, `ExpandResetReuse`, `SimpleGroundExpr`, `EmitUtil`, `EmitC`) and of `IR.ToIR`/`ToIRType` live in slean-compiler (`src/lcnf/impure/`, `src/to_ir.rs`, `src/to_ir_type.rs`), above the LCNF core they call, and stay compiler-ir's.
- IR: the generator and module skeletons, the compiler (LCNF, exact), and Lake (`Lake.*`, `slean-lake`, `slean-build`). Its port of `Lean.Compiler.LCNF.PublicDeclsExt` lives in slean-compiler-ir (`src/compiler/lcnf/public_decls_ext.rs`), below IR.CompilerM, which reads it, and stays IR's.
- elaborator core: the monad runtime, messages, traces; Meta, type classes, `simp`; `Lean.Meta.Match`, `Constructions`, `IndPredBelow`, `SizeOf`; the declaration elaborators (`Structure`, `Inductive`, `MutualInductive`, `ComputedFields`, `Match`, `PatternVar`, `MutualDef`), `Lean.Elab.Command` and the pretty printer; the all-Rust finish-line runs.
- frontend: the elaborator (`App`, `TermElabM`, `Term`, `Util`), info trees, snapshots, command driver.
- elab-do: `Lean.Elab.Do`, `Lean.Elab.BuiltinDo`, `Lean.Environment`, `CoreM`, `Lean.Exception`, `EnvExtension`.
- tactics: the tactic framework and built-in tactics, `Lean.Meta.Tactic.*` (`FunInd`, `TryThis`, `Try`, `Cbv`), `Lean.Elab.Tactic.Do`/`VCGen`, `Lean.Elab.Tactic.Grind`, `bv_decide`'s frontend.
- kernel performance: the kernels, `grind`, `sym`, import performance.
- runtime: the parser, the parser compiler, linters, `Lean.Expr`/`LocalContext`, the shared core helpers (`slean_core::rt`), `Lean.Server`, `Lean.Widget`, `Lean.DocString` and `Lean.Elab.DocString`.

## Post-port master plan (approved by vjeux, Dec 12 2026)

Every stage below runs in parallel across disjoint crates except where a dependency on Gate 0 (compiled `Lean.*`/`Lake.*` leaving the binary) is explicit. Every item respects the specs (`specs/001`–`041`, including `spec 003` FR14 zero-ACE file loading and `spec 035` SemVer release tags `v<lean>-slean.<major>.<minor>.<patch>`).

### Gate 0 — Zero-stub all-Rust `main` (done)
- Land the final 4 finish-line branches (`perf-jit` FR15/FR17/FR43 + FR18 plugin AOT shim + 4 IO symbols, `IR` `liftMacroM` = 0 Left across 151k lines, `olean/db` batch 18 dropping 2 dead `Hygiene` arms + regen, `compiler-ir` `handport1`).
- Flip `cargo xtask slean` default build to zero compiled `Lean.*`/`Lake.*`/`LeanExport.*` objects and zero link stubs.
- Verify straight off `main`: 4,560/4,560 real Lean tests, 8,713/8,713 Mathlib `--strict`, 71/71 community REPL, and a fresh 20-benchmark alternating-order all-Rust PGO `lean-bench` v2 scorecard.

### Phase 1 — Unify, delete sprint debt, and ship `v4.36.0-slean.1.0.0`
*No new features until duplication and transitional hybrid glue are cleaned up.*
1. **Single multi-call `slean` binary (`perf-daemon`, `perf-db`, spec 035):** *(done)* collapse the 7 binary crates (`lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, `kcheck`) into one `slean` executable dispatching on `argv[0]` with relative symlinks; drop compiled `Lean.*`/`Lake.*` from the archive (~1.39 GB → ~500–650 MB); keep bin-only splits for <10 s incremental dev rebuilds.
2. **Darwin arm64 & Linux portability (`perf-db`, spec 035):** finish native Apple Silicon build & Seatbelt `release verify` (`darwin_aarch64`), add macOS `getloadavg()`/`vm_statistics64`, and audit/lower Linux glibc/`libstdc++` portability floor.
3. **Public `README.md` & `v4.36.0-slean.1.0.0` release (`coordinator`, `perf-db`, on vjeux's go-ahead):** *(done)* replace placeholder README with `elan` install instructions + honest all-Rust PGO `lean-bench` scorecard; publish `v4.36.0-slean.1.0.0` (and `stable`) on `vjeux/slean`.
4. **Delete hybrid swap glue (`oracle`, `frontend`, `IR`, `compiler-ir` — after Gate 0):** remove `originals`, `SLEAN_RUST`/`SLEAN_RUST_CHECK`/`port::enabled` dispatch, `slean-leanobj` hybrid swap/crosscheck code, ~17,000 eager startup `dynsym::find` lookups, `porting/translate.tsv`, and hybrid-only `lean-patches`; prune `lean-calls` (20.4k LOC) and `lean-glue` strictly to `Init`/`Std`.
5. **Collapse duplicated crates & helpers:**
   - *(done)* Unify `slean-export` + `slean-leanexport` onto one NDJSON codec (`kernel-perf`, `perf-kernel`) + upstream `#16705` peak-RAM cut (1,076 → 363 MB): `slean-export` is gone, `slean-olean` and `slean-leanexport` write through `slean-ndjson`, `LeanExport.parseStream` reads through it (Dec 15), and `slean-leanexport`'s `visited.rs` is `#16705`'s `IndexSet`.
   - Wire `slean-build`'s daemon/action-cache directly onto `slean-lake` and delete `slean-build`'s duplicate Lake TOML/manifest/DAG parser (`IR`, `perf-daemon`).
   - Memoize `slean_record::keyed::ext_fp` (`perf-daemon`; `slean-hooks`, superseded by `slean-record`, was deleted on Dec 13, `frontend`).
   - Consolidate `slean-core` (`frontend`, `olean/db`): `slean-lean-core` was merged into `slean-core` on Dec 13 (`frontend`).
   - Replace remaining ~170 local `fn name(...)` helpers with `slean_core::rt::names::name` (`perf-rt`), sweep ~19 remaining monad-generic dictionary call sites (`tactics`), retire 136 inline-reached marks (`oracle`), and delete stray `main.rs` in `slean-ir`/`slean-simp`.
6. **Finish in-flight spec tracks:** `slean repl` FR6 (`cargo xtask repl bench` + pipelined parallelism, `perf-snapshot`, spec 034 → 11/11 FRs) and Reservoir (175) + Lean law (247) + Mega (5/5) corpora (`perf-corpus-lake`, spec 041).
7. **Build-time & generated-code reduction (vjeux, Dec 12):**
   - Drop `debug = 1` from `[profile.release]` (moving line tables to an opt-in `[profile.release-debug]` for profiling) to cut release LTO RAM and link time (`tactics`).
   - Split & prune the monolithic 393k-LOC `lean-types` crate (drop unused generated methods/types; split along Lean layers so Cargo builds them in parallel instead of blocking the entire DAG, `tactics` with `compiler-ir`).
   - Split giant `crates/*/src/gen/derived.rs` files (`slean-data` 89.8k LOC, `slean-lake` 30.6k LOC) per module so `rustc` type-checks and codegens them in parallel (`compiler-ir` with `olean/db`).
   - Replace 94k-LOC generated `slean-grammar` combinators (`term.rs` 24k, `command.rs` 19k) with compact static tables + tiny engine (`IR` on top of `grammar-gen` direct calls).
   - After Gate 0, reuse stock `Init`/`Std` static libraries directly (dropping compiled `Lean.*`/`Lake.*` C and the Lean build requirement on clean builds: done Dec 15, every version builds from its release and `xtask lean-build` is deleted) and prune `src/gen/`'s 867k LOC of hybrid `export!` glue strictly to `Init`/`Std`/plugin ABI symbols (`IR`, `compiler-ir`, `perf-db`).

### Phase 2 — Unlock held post-port performance & memory wins
*Exit: all 20 `lean-bench` v2 benchmarks ≤ 1.0× stock, `slean-kcheck` beats `gruszka` on wall & RAM, `slean-kcheck --olean` checks Mathlib ≤ 3 GB RAM, ship `v4.36.0-slean.2.0.0`.*
- **Porting ABI & runtime (`IR`, `olean/db`, `compiler-ir`, `perf-rt`, `runtime`):** direct Rust-to-Rust calls + inline all 583 held hot accessors (after Gate 0); `&Expr`/`&Name`/`&Environment` borrow sweep + `oracle` debug CoW detector; cut MT `lean_dec_ref_cold` contention (unlocking 16-core `slean repl` batch scaling); parallel HAMT `Drop` + fast pointer hashers; cross-language ThinLTO (`Init`/`Std` C + Rust) & BOLT evaluation; upstream runtime PRs (`#17085`, `#17053`/`#16098`/`#17071`, `#16014`/`#16015`/`#16013`/`#15992`, `#15258`, `#15693`, `ArrayMut::insert` `memmove`).
- **Elaborator, Meta, tactics & CLI (`perf-meta`, `elaborator core`, `kernel-perf`, `tactics`, `perf-sat`, `frontend`):** `slean-env` (`ParametricAttribute.getParam?`, borrowed `contains`/`findAsync?`, direct `isReservedName`, `resolveLocalName`); tag-test fast paths over `Expr::view`, `isDefEq`/`whnf`, reducibility memo, `DiscrTree.getKeyArgs`, upstream Meta/simp/TC PRs (`#16348`, `#16620`, `#17064`, `#17034`/`#17032`/`#15755`, `#15670`, `#14448`, `#15638`/`#15639`, `#8883`, `#16336`); postponed TC blocker wakeup + negative TC `SearchCard`; `LazyDiscrTree` in-place append + `IO.Ref` fix + per-module slices (`exact?`/`apply?`/`rw?`); `grind` `#16983`/`#16985`/`#16989` + opt-in e-graph lane; flat-`Vec` `bv_decide` bit-blasting/AIG; early batch `InfoTree` free (`#17088`), linter snapshot plumbing, `KeyedDeclsAttribute.addBuiltin` O(1) (`#17072`).
- **Fast kernel (`perf-kernel`, `olean/db`, spec 014):** 16-byte `ExprNode`s; skip 0.67 GB base expression index in `slean-kcheck` (Mathlib NDJSON 4.8 → ~3.2 GB); wire `slean-kcheck --olean` onto `slean-db`'s bounded proof tier (Mathlib `.olean` 24.8 → ~2.5 GB, enabling 50–220 GB closures); reclaimable `mmap` expression arena; parallelize `bulk_build_exprs` + outlier fixes (`3^D` `try_eta_struct`, bitset fvar dedup, multi-limb Nat peel, alpha-canonical digest).
- **Lake, incremental builds & AOT/JIT (`IR`, `perf-daemon`, `perf-jit`, `compiler-ir`):** native Lake builds on custom-target workspaces (`lean-patches/0071`, Mathlib no-op ~11 s → ~1 s) + `#15712`/`#15714`/`#16969`/`#15576`/`#15578`/`#16636`; declaration-level incremental elaboration B2–B4 + CoW zygote workers (spec 030); opt-in AOT/JIT passes (`flattenStructParams`, machine-word loops/bounds elision, unboxed `Option`/`Except`/`EST.Out`, `ScalarArgs` `#15641`, `PerceusReuse`, unified register VM, lazy `[init]` IR).

### Phase 3 — Compact `.slean` format & `vjeux/slean-cdn`
- **Compact `.slean` interface tier (`olean/db`, `perf-db`, spec 018):** apply our existing relative-varint + zstd proof codec (~3 B/expr) to interface terms, drop per-expression fingerprints (772 → ~13 MB per-constant/per-module only), compress records/indexes, and add 8-lane SIMD BLAKE3 → Mathlib **~180–250 MB interface** (+ 271 MB optional proofs) and Lean core **~50–80 MB**.
- **Standalone `.slean` hydration (`olean/db`, `perf-db`):** hydrate `Lean.Environment`, pure-data extension entries (zero raw pointers), and prebuilt global `DiscrTree`s directly from `.slean` with zero `.olean` files required on disk; lazy `addImportedFn` (`#17152`); transparent `.olean` fallback + `--emit-olean` for `comparator`/mixed teams.
- **`vjeux/slean-cdn` & <50 MB bootstrapper (`perf-db`, `perf-daemon`):** host Lean core, tagged Mathlib releases, and top Reservoir packages on GitHub Releases indexed by a static `index.json` keyed on `(lean_version, format_version)` (zero API limits, 1-line switch to Cloudflare R2 if daily commits are ever added), plus an optional ~15–35 MB multi-call installer pulling `.slean` from the CDN.

### Phase 4 — Memory safety & zero-ACE file loading (parallel)
- **Complete `spec 003 DEC-4` unsafe removal (`frontend`):** 100% of non-tier-1 crates under `#![forbid(unsafe_code)]`, every tier-1 block audited with a checked `// SAFETY:` comment; audit `slean-rt-core` and `slean-ir` with routine `--memcheck`/ASAN/Miri checks (`frontend`, `perf-rt`).
- **Close all 6 disk file-loading ACE gaps (`spec 003 FR14`, `spec 017 DEC-2`):**
  1. `slean-olean-abi` (`olean/db`): validate every pointer, alignment, tag, region bound, and `LeanMPZ.m_digits` (including fast path); forbid v3 closures/thunks/tasks on import & REPL unpickle; fall back to regenerating from `.lean` source on failure.
  2. `slean-db` / `slean-term` (`olean/db`, `perf-kernel`): never trust `PartRec.root` on untrusted `.slean`; bounds-check `Frozen` `mmap` headers/IDs; keep extension entries pointer-free.
  3. `slean-image` (`runtime`): validate pointers + restrict targets to known registered functions, or replace with pointer-free `.slean` hydration.
  4. `slean-ir` cached `.so` (`perf-jit`): compile in memory with Cranelift JIT or require verified-only cache (never `dlopen` unverified disk `.so`s).
  5. Lake `preferReleaseBuild` / `precompileModules` (`IR`, `perf-daemon`): never `dlopen` prebuilt `.so`/`.dylib` from downloaded archives; run `.ir` through our compiler/JIT and keep `dlopen` strictly for explicit CLI `--plugin`/`--load-dynlib` or locally compiled sources.
  6. `.ir` `@[extern]` (`perf-jit`): allowlist runtime/`Init`/`Std` symbols or gate untrusted FFI `dlsym`.

### Zero C — Init and Std in Rust (vjeux, Dec 14 2026; spec 002 FR29, FR30, DEC-14, DEC-15)
vjeux, Dec 14 12:42 PT: "nonono, don't do the pragmatic one, build the full zero-C compiler. This is the whole point of the project." Lead: elaborator core. `cargo xtask link-check --init-std` measures what is left: 1,469 symbols of compiled Init and Std that Rust references (Dec 14, before the lanes' ports).
1. **slean-init skeleton** (done, a9baf2201): one module and one `ports.txt` section per lane; `xtask stdlib` swaps Init and Std modules like Lean's, their originals kept while forwarders reach them (abi-gen's forwarders from the release's own objects, eb216648c; derived instances into slean-init, 0157ffb59).
2. **Port the hot Init and Std code Rust calls**, in parallel, each lane in its own module: `system` (runtime), `core_data` (frontend), `arith` (perf-kernel), `tactics` (tactics), `sat` (perf-sat); callers switched with `direct-calls --write` in the same batch. Ports pass the full corpus with reverse FFI included (`tests/lake/examples/reverse-ffi`).
3. **The cold tail compiled from IR** (perf-jit, spec 002 FR30, DEC-15): every Init and Std module compiled by slean's own AOT backend from its IR into the archive linked in place of `libInit.a`, `libStd.a` and their originals (`--gc-sections` keeping what is referenced); opt-in until startup and lean-bench measure flat against main, then the default. Init and Std run no `builtin_initialize` and one `initialize`, so their startup stays the modules' initializers in the normal chain.
4. **No Lean C and no elan in the toolchain**: CaDiCaL built from source with Lean's bindings in Rust (done, 4bdc95963), `bin/cadical` slean's own (CaDiCaL's App ported), Lean's whole library built from its pinned sources by slean (`xtask slean --library-from-source`, spec 004 FR31: 2,591 modules in about 220 s, full corpus green with no release `.olean`).
5. **A plain `cargo build -p slean-cli`**: what no port defines and no xtask step links resolves at run time (`resolve_symbol`, whole modules compiled once and cached), lean-calls items calling through per-symbol slots; never at startup.

### Phase 5 — Ecosystem, platforms, AI-for-math & Lean v4.37.0
- **`linux_aarch64` packaging + macOS single-range `mmap` reservation** (`perf-db`, spec 035); Windows if requested.
- **AI-for-math prover benchmarks** (`perf-snapshot`, `perf-corpus-lake`): `slean repl` + `verify-batch` on Goedel-Prover, Kimina, Pantograph, LeanDojo, MiniF2F, PutnamBench, OpenAI math (`EffectiveABC`), `grh-lean`.
- **Multi-version Lean API compatibility (`v4.33`–`v4.37`, `multi-version`, spec 036):** single `main` codebase with compile-time version features (`lean_4_33`..`lean_4_37`, default `lean_4_36`), version-parameterized `xtask abi-gen`/`slean`, thin version-adapter modules for the ~20 core layout/wire breaks and ~15 C-ABI shims, rolling out `v4.35.0` → `v4.37.0` → `v4.34.1` → `v4.33.1` with zero regressions on `v4.36.0`.
- **Branding & ecosystem readiness** (`coordinator`, all tracks): reserve `slean` on crates.io / org / domain on go-ahead.
- **Long-horizon bets (after Phases 1–3):** `NativeHeap`/lazy `CompatHeap` membrane, compiled `simp` automata, cross-build proof cache, deterministic parallel elaboration + pure-Rust `Float` transcendentals, defunctionalized scheduler.
