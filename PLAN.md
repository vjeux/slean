# Plan

Target: Lean v4.36.0 (lean4 tag `v4.36.0`, Mathlib tag `v4.36.0`). Move to v4.37.0 when it is released.

Work is split into tracks. Each track owns its crates and has milestones. The reference Lean is the oracle for every milestone that claims compatibility.

## Wave 1 (from week 1)

### Kernel: `slean-term`, `slean-export`, `slean-kernel`, `slean-kernel-lean`, `slean check`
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
- From week 2: the porting framework (P0) and the frontend's share of the port (below).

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

## The Rust port (from week 2)

The whole implementation moves to Rust, not just Lean's C++ half: parser, elaborator (`Lean.Elab`), `Lean.Meta`, tactics, compiler (LCNF, IR, code generation), Lake, server, pretty printer. `Init` and `Std`, the library people import, stay Lean, as does user and Mathlib code (tactics, macros, elaborators, `#eval`, `lakefile.lean`), compiled and run by slean and calling the Rust implementation through Lean's API. The declarations of `Init` and `Std` stay Lean (the library everything is proved against); the executable code of their hot functions moves to Rust by symbol replacement (runtime track, after R3, profiled on Mathlib's metaprograms once native compilation works), keeping observable behavior and outcome parity with the oracle. [PORTING.md](PORTING.md) has the inventory, the order and how a port plugs in.

How: [PORT-DESIGN.md](PORT-DESIGN.md), agreed with vjeux on Dec 8; it supersedes the module-swap method used on Dec 8 morning. In short:
- Faithful port on Lean's object model. Layouts and symbols that remaining compiled Lean code touches stay fixed, found by IR scans. Messages, traces, answer order and heartbeat limits stay observable. Rust-native data only where it never escapes to Lean code.
- One crate per subsystem, one Rust file per Lean file, one function per definition. Generated views, module skeletons, symbol forms and registration data. A hand-written monad runtime.
- Results-only checks: smoke runs while writing; Lean's tests and lean-bench before landing; Mathlib nightly.
- Order by profile share (type classes and the unifier, then `simp`, then the elaborator and tactics), each subsystem optimized right after it's ported.

Milestones:
- **Weeks 1–2.** Generator, monad runtime, IR scans. Pilots on `SynthInstance`, a monad-generic module, an extension-table module, `Parser.Term` and a `grind` solver file, then a re-estimate from their measured rates.
- **Week 4.** Core vocabulary, Meta and type classes in Rust; Lean's type class and unifier trace tests green.
- **Week 6.** Every subsystem ported except stragglers (the exact compiler takes 3–4 weeks after the generator).
- **About week 8.** Lean's compiled implementation leaves the binary; Mathlib builds identically on the all-Rust slean. The honest range is 7–10 weeks until the pilots measure it.

Owners:
- IR + frontend: the generator and module skeletons. IR: the compiler, exact.
- elaborator core: the monad runtime, messages, traces; Meta, type classes, `simp` (critical path).
- olean/db: core vocabulary, `Lean.Data` containers, environment, extensions, import path, .olean writer.
- frontend: the elaborator, info trees, snapshots, command driver.
- tactics (new agent): the tactic framework and built-in tactics, `bv_decide`'s frontend.
- kernel + kernel performance: `grind`, `sym`.
- runtime: the parser, the parser compiler, the pretty printer, linters.
- build: Lake on `slean-build`, then the server.
- oracle: test infrastructure and measurement.
- Dec 9, twenty agents (spec 006 DEC-4), each taking a separable part of a large share:
  - elab-do: `Lean.Elab.Do`, `Lean.Elab.BuiltinDo`.
  - elab-decl: `Lean.Elab.Structure`, `Inductive`, `MutualInductive`, `ComputedFields`, `Match`, `PatternVar`.
  - tactic-meta: `Lean.Meta.Tactic.FunInd`, `TryThis`, `Try`, `Cbv`, `IndependentOf`, `Lean.Elab.Tactic.Try`.
  - tactic-do: `Lean.Elab.Tactic.Do`, `Lean.Elab.Tactic.VCGen` (mvcgen).
  - server: `Lean.Server`, `Lean.Widget`.
  - lake-config: the rest of `Lake.Config`, `Lake.Toml`, `Lake.Util`.
  - meta-match: `Lean.Meta.Match`, `Lean.Meta.Constructions`, `IndPredBelow`, `SizeOf`.
  - compiler-ir: `Lean.Compiler.IR` and the other non-LCNF `Lean.Compiler` modules.
  - grind-elab: `Lean.Elab.Tactic.Grind` and part of `Grind.Arith.CommRing`.
  - docstring: `Lean.Elab.DocString` and the rest of `Lean.DocString`.

## Rough timeline

| Weeks | Milestones |
|---|---|
| 1 | K1, R1, F1, I1 started, O1, O2, Q1, B0, B1 started, E0 |
| 2 | K2, K3, R2, O3, Q2, B1, E1 |
| 3–4 | F2, R3, I2, B2, E2 |
| 4–6 | F3, B3, B4; elaborator fast mode; published speed comparison with Lean |
