# Outline of the book as approved

This outline is generated from the approved pages in `chapters/`: each chapter's title and subtitle, the sections of its backbone, its deep dives with their status lines, and its figures. It describes only what the pages contain. The planning outline written before the chapters, `OUTLINE.md`, is kept separately as history; where the two differ, this one is current.

## Chapter 0 — Introduction to the Lean compiler (`chapters/00-introduction/`)

*What happens to a Lean file, and what this book is about*

**Backbone (`index.md`).** Sections:

- One file, start to finish
- The pipeline
- What is trusted
- Where the time goes
- slean: the same answers
- How to read this book

**Figures.**

- Figure 0.1 — The pipeline, stage by stage (`index.md`, interactive)
- Figure 0.2 — Shares of the CPU profile of a 38,409-file formalization (`index.md`, static)

## Chapter 1 — Object representation and memory management (`chapters/01-objects/`)

*Representation, reference counting and allocation*

**Backbone (`index.md`).** Sections:

- Memory layout of a two-element list
- Tagged immediates
- The object header
- Roots, heap edges and borrows
- Memory reclamation: tracing, reference counting and regions
- Reference-count states
- Owned and borrowed parameters, and reset and reuse
- Heartbeat accounting
- mimalloc and slean's allocator
- Rust ownership types for Lean objects

**Deep dives.**

- `01-rustalloc.md` — **The allocator: segments, thread-local heaps, and page reclamation**. Status: on in every binary built with slean's runtime.
- `02-freeze-shared.md` — **Freezing shared declarations**. Status: on in batch elaboration, off in long-lived processes.
- `03-rc-exclusivity-bugs.md` — **Reference-count bugs: quadratic copying and leaked references**. Three failure patterns in hand-written ownership code.
- `04-aba-ptrmap.md` — **Address-keyed caches and ABA reuse**. Status: on; tables keyed by object addresses own their keys, or rely on a stated owner that outlives them.

**Figures.**

- Figure 1.1 — Word layout of a list value (`index.md`, interactive)
- Figure 1.2 — Reference-count states and transitions (`index.md`, interactive)
- Figure 1.3 — Reset and reuse in `bump` on exclusive and shared input (`index.md`, interactive)
- Figure 1.4 — Address-to-page lookup (`01-rustalloc.md`, interactive)
- Figure 1.5 — Destructor order and heap abandonment at thread exit (`01-rustalloc.md`, interactive)
- Figure 1.6 — Cross-thread frees with and without sweeps (`01-rustalloc.md`, interactive)
- Figure 1.7 — Cache-line transfers for a shared reference count (`02-freeze-shared.md`, interactive)
- Figure 1.8 — Freezing with a concurrent count update (`02-freeze-shared.md`, interactive)
- Figure 1.9 — `Array.push` on an exclusive and a shared array (`03-rc-exclusivity-bugs.md`, interactive)
- Figure 1.10 — `ParserState` capture under `withPosition` (`03-rc-exclusivity-bugs.md`, interactive)
- Figure 1.11 — Address reuse with bare and owning caches (`04-aba-ptrmap.md`, interactive)

## Chapter 2 — Parsing, macros and source locations (`chapters/02-syntax/`)

*From UTF-8 bytes to syntax trees, and from user notation to core syntax*

**Backbone (`index.md`).** Sections:

- The syntax tree of a `def` command
- Parser functions and the parser state
- Tokens without a lexer
- Syntax categories and Pratt parsing
- Alternatives, backtracking and choice nodes
- Memoizing category parsers
- Extending the grammar at elaboration time
- Source positions: `SourceInfo` and `FileMap`
- Macro expansion and hygiene
- The design space of parsers and macros
- slean's parser

**Deep dives.**

- `01-parser-state-updates.md` — **In-place updates of the functional parser state**. Status: on.
- `02-source-positions.md` — **FileMap construction and position lookup**. Status: the per-string memo is on; a column index for long lines is a proposal.
- `03-pretty-printer-combinators.md` — **Formatter and parenthesizer combinators**. Status: on. Parenthesizing and formatting are still slower than in stock Lean; the measured times are given below.
- `04-unused-variables-linter.md` — **Range memos and stack search in the unused-variables linter**. Status: on.

**Figures.**

- Figure 2.1 — Syntax tree of `def two := 1 + 1` with byte ranges (`index.md`, static)
- Figure 2.2 — Pratt parsing of `a * b + c` and `a + b * c` (`index.md`, interactive)
- Figure 2.3 — Byte offsets, Lean positions and LSP positions (`index.md`, static)
- Figure 2.4 — Hygienic and unhygienic expansion of `use_x` (`index.md`, interactive)
- Figure 2.5 — One push with an exclusive and with a shared state (`01-parser-state-updates.md`, interactive)
- Figure 2.6 — Line-table construction per code element (`02-source-positions.md`, interactive)
- Figure 2.7 — Column lookup cost on one long line (`02-source-positions.md`, interactive)
- Figure 2.8 — Parenthesization of `a * (b + c)` and `a + b * c` (`03-pretty-printer-combinators.md`, static)

## Chapter 3 — Environments and module imports (`chapters/03-environment/`)

*From `.olean` files on disk to one `Environment` in memory*

**Backbone (`index.md`).** Sections:

- The cost of `import Mathlib`
- Names and constants
- Module data
- Import order
- Import levels
- Building the constant map
- The environment after import
- Environment extensions
- The design space of module loading
- slean's import path
- The knowledge database

**Deep dives.**

- `01-lazy-extension-states.md` — **Lazy imported extension states**. Status: on.
- `02-import-images.md` — **Import images**. Status: on; an image is saved when its key recurs in a later build, under the conditions below.
- `03-region-archives.md` — **Region archives and constant maps**. Status: constant maps on; region archives on where an archive has been built.
- `04-name-resolution.md` — **Name resolution and builtin attribute tables**. Status: on.

**Figures.**

- Figure 3.1 — Duplicate declarations across modules (`index.md`, interactive)
- Figure 3.2 — Extension import costs on `import Lean` (`index.md`, static)
- Figure 3.3 — Extension states computed at import and at first use (`01-lazy-extension-states.md`, interactive)
- Figure 3.4 — Fixing an image's pointers after a dependency region moves (`02-import-images.md`, interactive)
- Figure 3.5 — Layout of a region archive (`03-region-archives.md`, static)
- Figure 3.6 — Mapping regions from files and from an archive (`03-region-archives.md`, interactive)

## Chapter 4 — Elaboration and metavariables (`chapters/04-elaboration/`)

*From syntax with omitted information to fully explicit terms*

**Backbone (`index.md`).** Sections:

- Holes in a term
- Terms
- Bound and free variables
- Cached data in every term
- Metavariables
- The elaboration monads
- Postponement
- Weak head normal form
- Definitional equality
- Assigning metavariables
- The design space of elaboration
- slean's elaborator

**Deep dives.**

- `01-sharing-aware-walks.md` — **Traversals of shared terms**. Status: on.
- `02-borrowing-hot-paths.md` — **Borrowed terms on the definitional-equality path**. Status: on.
- `03-wake-on-assignment.md` — **Skipping repeated type class problems**. Status: measured and not adopted.

**Figures.**

- Figure 4.1 — Solving `?m a =?= Nat.add a a` (`index.md`, interactive)
- Figure 4.2 — Tree walk and DAG walk of a tower term (`01-sharing-aware-walks.md`, interactive)
- Figure 4.3 — Pending instance problems in one elaboration (`03-wake-on-assignment.md`, static)

## Chapter 5 — Proof search and automation (`chapters/05-search/`)

*Type class resolution, discrimination trees, `simp`, `grind` and `bv_decide`*

**Backbone (`index.md`).** Sections:

- A tie between instances
- Tabled resolution
- The order of candidates
- Discrimination trees
- `simp`'s candidate order
- `grind` and `bv_decide`
- Heartbeats and reproducibility
- The design space of proof search
- slean's proof search

**Deep dives.**

- `01-ties.md` — **Search order is part of the input**. Status: on.
- `02-heartbeats.md` — **Heartbeat charges in Rust code**. Status: on; exact parity with stock Lean's counts is not a goal of this change.
- `03-library-search-indexes.md` — **Library-search indexes**. Status: in-place growth on; saved per-module slices on, saved only by long-lived processes by default.
- `04-sat-pipeline.md` — **`bv_decide` over flat buffers**. Status: the flat checker, the flat bit-blaster and the in-process solver are on; the solver portfolio and the answer cache are opt-in.

**Figures.**

- Figure 5.1 — Candidate order for `Shape Nat` (`index.md`, interactive)
- Figure 5.2 — The two tie rules (`01-ties.md`, static)
- Figure 5.3 — Goals explored before the heartbeat cutoff (`02-heartbeats.md`, interactive)

## Chapter 6 — Kernel checking and normalization (`chapters/06-kernel/`)

*The trusted core: Lean's kernel, slean's exact copy of it, and a second kernel that evaluates*

**Backbone (`index.md`).** Sections:

- Checking `theorem two : 1 + 1 = 2`
- The de Bruijn criterion
- Terms, de Bruijn indices and substitution
- Type inference in `infer_type_core`
- Weak head normal forms: `whnf_core` and `whnf`
- Definitional equality in `is_def_eq_core`
- Inductive types, quotients and resource limits
- `leanchecker`, lean4export and the Lean Kernel Arena
- Design alternatives for a kernel
- The exact kernel and the evaluation-based kernel in slean

**Deep dives.**

- `01-expr-node.md` — **Hash-consed expression nodes and support masks**. Status: on. Every slean term store uses this layout, and the evaluation-based kernel reads it.
- `02-nbe-support-masks.md` — **Normalization by evaluation with trimmed closures**. Status: on in the evaluation-based kernel, which `slean check` uses, and which `leanchecker` and `addDecl` use under `SLEAN_KERNEL=nbe`.
- `03-parallel-sessions.md` — **Parallel work stealing, sessions and forward-reference resets**. Status: on in the evaluation-based kernel's parallel checks, used by `slean check` and by `leanchecker` under `SLEAN_KERNEL=nbe`.
- `04-idtable-ndjson.md` — **Linear-probing hash-consing tables and NDJSON parsing**. Status: on. The tables serve every check of the evaluation-based kernel; the reader serves every `slean check` of an export.
- `05-speculative-checks.md` — **Speculative kernel checks and the evaluation-based kernel on `addDecl`**. Status: speculative checks on by default, off with `SLEAN_PAR_KERNEL=0`. The evaluation-based kernel on `addDecl` is opt-in with `SLEAN_KERNEL=nbe`, and the differential mode with `SLEAN_FAST_KERNEL_CHECK=1`.
- `06-leanchecker.md` — **Bulk verification in `leanchecker` with the evaluation-based kernel**. Status: opt-in with `SLEAN_KERNEL=nbe`. Without it, slean's `leanchecker` replays modules exactly as stock Lean's does.

**Figures.**

- Figure 6.1 — Reductions in the kernel check of `two` (`index.md`, static)
- Figure 6.2 — Nodes rebuilt by `instantiate` (`index.md`, static)
- Figure 6.3 — The order of tests in `is_def_eq_core` (`index.md`, static)
- Figure 6.4 — Kernel routing under `SLEAN_KERNEL=nbe` (`index.md`, interactive)
- Figure 6.5 — `Nat.succ #0` as Lean's `Expr.app` and as slean's `ExprNode` (`01-expr-node.md`, static)
- Figure 6.6 — Interning `Nat.succ #0` from two threads (`01-expr-node.md`, static)
- Figure 6.7 — The support mask of `f #0 #2 #5` under binders (`01-expr-node.md`, interactive)
- Figure 6.8 — A closure trimmed to its support (`02-nbe-support-masks.md`, interactive)
- Figure 6.9 — Instantiating `map`'s type along its Pi terms (`02-nbe-support-masks.md`, static)
- Figure 6.10 — Structure eta on a proof before `And.rec` reduces (`02-nbe-support-masks.md`, static)
- Figure 6.11 — Four workers splitting one work list by half stealing (`03-parallel-sessions.md`, interactive)
- Figure 6.12 — The reset decision for a declaration taken out of order (`03-parallel-sessions.md`, static)
- Figure 6.13 — Probing a linear-probing `IdTable` (`04-idtable-ndjson.md`, interactive)
- Figure 6.14 — Parsing `12345678` with three multiplications (`04-idtable-ndjson.md`, static)
- Figure 6.15 — The export reader's pipeline (`04-idtable-ndjson.md`, static)
- Figure 6.16 — The chain of checks with and without speculation (`05-speculative-checks.md`, interactive)
- Figure 6.17 — A speculation's read log against the real environment (`05-speculative-checks.md`, static)
- Figure 6.18 — Decision tree of `SLEAN_KERNEL=nbe` for one declaration (`05-speculative-checks.md`, static)
- Figure 6.19 — Per-module replays against one decoded closure (`06-leanchecker.md`, static)
- Figure 6.20 — Import bit sets for a five-module closure (`06-leanchecker.md`, static)
- Figure 6.21 — `leanchecker --fresh` wall times on a logarithmic scale (`06-leanchecker.md`, static)

## Chapter 7 — Compilation and execution (`chapters/07-execution/`)

*Lean's code generator and interpreter, and slean's interpreter, JIT compiler and native libraries*

**Backbone (`index.md`).** Sections:

- Code that runs while Lean checks a file
- LCNF: base, mono and impure phases
- Reference counts, boxing and reuse
- IR, C and module initializers
- Lean's IR interpreter
- Design alternatives for running code
- The compiler in slean
- The interpreter, JIT and native libraries in slean

**Deep dives.**

- `01-interpreter.md` — **The IR interpreter in slean-ir**. Status: on. slean-ir's interpreter runs IR in place of Lean's C++ interpreter in every slean binary; the JIT and native libraries of the next deep dives build on it.
- `02-cranelift-jit.md` — **Cranelift compilation of hot IR functions**. Status: on by default; `SLEAN_JIT=0` turns it off. The JIT compiles IR into the running process with Cranelift, and every result must be what the interpreter alone gives.
- `03-aot-libraries.md` — **Ahead-of-time libraries for packages**. Status: on by default; `SLEAN_AOT=0` turns it off. `slean build` compiles every module of a workspace's packages with Cranelift and links the objects into one base library for the workspace, plus an overlay after edits; slean loads them while they are current.
- `04-native-plugins.md` — **Native plugins, shims and sealed libraries**. Status: partly built. Plugins load on slean's binary through stub libraries and shims, cached libraries load only with a seal, and pure-Lean `precompileModules` libraries run on Cranelift without `clang`; measurements on real packages are still to come.
- `05-exact-compiler.md` — **Byte-identical LCNF and IR passes in Rust**. Status: on. slean's code generator, `slean-compiler` and `slean-compiler-ir`, renders Lean's `Lean.Compiler` in Rust, file by file, and its output must be Lean's byte for byte.

**Figures.**

- Figure 7.1 — The LCNF pass list of Lean v4.36.0 (`index.md`, static)
- Figure 7.2 — Reset and reuse in `Demo.map._redArg` (`index.md`, interactive)
- Figure 7.3 — Calls between interpreted and native code (`index.md`, static)
- Figure 7.4 — Four ways slean runs a compiled Lean function (`index.md`, static)
- Figure 7.5 — `Demo.map._redArg` decoded into `Code` (`01-interpreter.md`, static)
- Figure 7.6 — Interpreter reuse across top-level calls (`01-interpreter.md`, interactive)
- Figure 7.7 — The JIT threshold on two workloads (`02-cranelift-jit.md`, interactive)
- Figure 7.8 — A call through a lazy slot (`03-aot-libraries.md`, static)
- Figure 7.9 — Base library and overlay after an edit (`03-aot-libraries.md`, static)
- Figure 7.10 — Loading a plugin on a binary without Lean's compiled code (`04-native-plugins.md`, static)
- Figure 7.11 — The seal check before a cached library is opened (`04-native-plugins.md`, static)
- Figure 7.12 — One closed term against a fresh object per call (`05-exact-compiler.md`, static)
- Figure 7.13 — Scope sets as copies and as an undo trail (`05-exact-compiler.md`, interactive)

## Chapter 8 — Module formats and storage (`chapters/08-storage/`)

*`.olean` files as memory images, what reading them trusts, and slean's validated, pointer-free and content-addressed formats*

**Backbone (`index.md`).** Sections:

- Compacted regions
- `Nat.add` in a compacted region
- The header and the base address
- Module parts
- Reading a region
- Checks on read
- The design space of persistent heaps
- Storage in slean

**Deep dives.**

- `01-validating-regions.md` — **Region validation**. Status: on. slean checks the objects of every data region it reads, `.olean` parts, `.ir` files, REPL pickles and index caches, before it follows their pointers. `SLEAN_OLEAN_VALIDATED=0` turns off the persistent record of validated files.
- `02-value-store.md` — **The value store**. Status: on wherever slean writes a `.slean` file: the Lean core a release may ship as one store, prebuilt downloads and databases. Every module file of a store is re-created from it byte for byte.
- `03-native-format.md` — **`.slean` files and the region cache**. Status: reading is on: `lean` reads a module from its directory's store, or from the module's own `.slean` file when the directory has no `.olean` file for it. Writing modules as `.slean` files is opt-in: `lean -o M.slean`, or `SLEAN_NATIVE_SLEAN=1` for a Lake build. `SLEAN_OLEAN=1` reads and writes `.olean` files only.
- `04-distribution-and-proof-cache.md` — **Content-addressed distribution and a proof-term cache**. Status: both opt-in. `SLEAN_CDN=1` fetches prebuilt stores from slean's CDN, and a mirror's URL in its place fetches from the mirror; `SLEAN_PROOF_CACHE=<dir>` turns on the proof-term cache. slean's specifications plan both as defaults: the CDN for builds, the proof cache for batch elaboration outside the editor.

**Figures.**

- Figure 8.1 — The name `Nat.add` as a 240-byte region (`index.md`, static)
- Figure 8.2 — The fast path and the slow path (`index.md`, interactive)
- Figure 8.3 — What each path into memory checks (`index.md`, static)
- Figure 8.4 — Validating the `Nat.add` region (`01-validating-regions.md`, interactive)
- Figure 8.5 — The validation record (`01-validating-regions.md`, static)
- Figure 8.6 — The `Nat.add` region as value-store rows (`02-value-store.md`, static)
- Figure 8.7 — Mathlib as a delta over Lean's core (`02-value-store.md`, static)
- Figure 8.8 — A full and a packed `.slean` file (`03-native-format.md`, static)
- Figure 8.9 — A cold and a warm import from a store (`03-native-format.md`, interactive)
- Figure 8.10 — A verified fetch (`04-distribution-and-proof-cache.md`, static)
- Figure 8.11 — A proof-cache lookup (`04-distribution-and-proof-cache.md`, interactive)

## Chapter 9 — Builds, language servers and the REPL (`chapters/09-workbench/`)

*Rebuilding only what changed: for a whole library, for the file open in an editor, and for a machine prover's stream of attempts*

**Backbone (`index.md`).** Sections:

- Three workloads
- Lake's traces
- Early cutoff
- The language server
- REPLs for machine provers
- The design space of incremental builds
- Measured dead ends
- Builds, daemons and the REPL in slean

**Deep dives.**

- `01-recorded-reads.md` — **Recorded reads**. Status: an opt-in measurement. `SLEAN_RECORD_LOG` makes slean record what every command reads and writes, and `slean-record-report` compares two recordings; the resident daemon's opt-in fast path uses the recordings. Reuse of recorded results across processes and machines is planned.
- `02-resident-daemons.md` — **The resident daemon**. Status: opt-in. With `SLEAN_DAEMON=1`, or `slean --daemon File.lean`, a check of one file goes to a warm daemon process, and slean's `lake build` goes to a warm Lake daemon; `SLEAN_DAEMON_FAST=1` adds the fast path for edits that later commands cannot see.
- `03-lake-exact-builds.md` — **Builds that match Lake's traces**. Status: on for the workspaces it covers. slean's `lake` runs `lake build`, `lake setup-file` and `lake env` natively, on slean's build engine, and hands every other invocation to Lean's own Lake, compiled into the same binary; `SLEAN_LAKE_NATIVE=0` sends everything to Lean's Lake. `slean build` is slean's own command on the same engine.
- `04-snapshots-and-repl.md` — **The REPL and proof-state snapshots**. Status: `slean repl` is a separate command that implements the community REPL's protocol, with the reference's responses as its target; its extensions are opt-in, under a top-level `slean` key in requests. slean's language server adds snapshot methods under `$/slean/`, which only clients that call them use.
- `05-statements-first.md` — **Statements-first scheduling**. Status: planned. Starting a module's dependents in other modules once its statements are known, before its proofs are checked, needs per-declaration outputs from slean's frontend; Lean already does the within-file version.

**Figures.**

- Figure 9.1 — How `Demo.B`'s trace sees its import (`index.md`, static)
- Figure 9.2 — Proof edits and two kinds of importer (`index.md`, interactive)
- Figure 9.3 — Snapshots after an edit at command 62 (`index.md`, static)
- Figure 9.4 — Commands reported reusable after the command-62 edit (`01-recorded-reads.md`, interactive)
- Figure 9.5 — Checking a recording (`01-recorded-reads.md`, static)
- Figure 9.6 — Routing a check to a daemon (`02-resident-daemons.md`, static)
- Figure 9.7 — The fast path's decision (`02-resident-daemons.md`, interactive)
- Figure 9.8 — Longest remaining path first (`03-lake-exact-builds.md`, interactive)
- Figure 9.9 — Mathlib's two bounds (`03-lake-exact-builds.md`, static)
- Figure 9.10 — A slow request at the head of the queue (`04-snapshots-and-repl.md`, interactive)
- Figure 9.11 — Branching from a captured proof state (`04-snapshots-and-repl.md`, static)
- Figure 9.12 — File-level and statements-first schedules (`05-statements-first.md`, static)
