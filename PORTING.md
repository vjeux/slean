# Porting Lean to Rust

Frozen at the end of Phase 1 (Dec 16): `cargo xtask porting`, which generated it from Lean v4.36.0's sources, was deleted with the Phase 1 trackers (spec 006 FR11).

slean ports Lean's whole implementation to Rust, module by module and faithfully (the approach of TypeScript's port to Go): each Rust module replaces a compiled Lean module behind the same C symbols and `@[export]`s, on Lean's own objects wherever Lean code can see them, so the mixed system always runs and the oracle checks every step. `Init` and `Std`, the library people import, keep their declarations in Lean (proofs refer to them by name) while their compiled code moves to Rust too (slean-init, spec 002 DEC-14: no Lean-generated C at the end); user and Mathlib code (tactics, macros, elaborators, `#eval`, `lakefile.lean`) stays Lean, compiled and run by slean and calling the Rust implementation through Lean's API. Method, milestones (P0 to P4) and owners: [PLAN.md](PLAN.md), "The Rust port".

## How a port plugs in

- **Design** (vjeux, Dec 8): PORT-DESIGN.md. Lean's object model stays (layouts, symbols, calling conventions), its algorithms are ported line for line (messages, traces, answer order and limits are observable), and its module structure is mirrored: one Rust file per Lean file in the subsystem's crate, one function per definition, same names and order. Data that never escapes to Lean code (type class tables, grind's queues, the compiler's pass data, Lake's scheduler) is plain Rust. Order by profile share: type classes and the unifier, then simp, then the elaborator and tactics, each optimized right after it passes the results bar.
- **Crates and owners** (PORT-DESIGN.md section 6; SAFETY.md's tiers): lean-obj (tier 1, the object core: frontend, with elaborator core's monad handles, catch combinators and closures, and runtime's Shared/Persistent), lean-types and lean-glue (generated views and their glue: frontend), IR's typed calls and exports (`import!`/`export!`), slean-core (core vocabulary, Lean.Data, Environment, extensions: olean/db), slean-meta and slean-simp (MetaM, type classes, simp, the monad runtime: elaborator core), slean-elab (elaborators, info trees, snapshots, the command driver: frontend), slean-tactic (tactics), slean-grind and slean-sym (kernel, kernel-perf), slean-parser, slean-pp (runtime) and the linters (slean-elab's linter module), slean-compiler (IR), slean-lake and slean-server (build). lean-abi (the first generated layer, with unchecked accessors) was deleted Dec 11: code uses lean-types.
- **Memory safety** (SAFETY.md, spec 003): three tiers. Tier 1 (lean-obj, the runtime and the few crates that map files or run machine code) holds every `unsafe` block, each with a `SAFETY:` comment, within a reviewed budget. Tier 2 (glue: lean-glue, IR's exports and imports) is generated invocations of lean-obj's macros only. Tier 3 is everything else, ported code included: `#![forbid(unsafe_code)]`. A porting crate's unsafe count may only go down until it reaches zero and joins the forbid list (`cargo xtask unsafe-report --check`, run by CI and `cargo xtask pre-push`). Ported code writes no `unsafe`: what the safe API lacks goes into lean-obj (or the generator) first. First-attempt files (`legacy/`) count as tier 1 until their owner rewrites them.
- **Generated layer** (`cargo xtask abi-gen --safe`, crates/lean-abi-gen; checked in under crates/lean-types/src/gen/, one file per Lean module, never edited by hand; spec 026). From the layouts Lean's compiler stores in the .olean files (ctorLayoutExt, impureTypeExt, impureTrivialStructureInfoExt), every Lean type is `lean_obj::Lean<kinds::T>` at the path of its module (`Lean.Meta.Context` of Lean/Meta/Basic.lean is `lean_types::lean::meta::basic::Context`). `t.view()` destructures it after checking its shape (boxed or constructor object, tag, field count, scalar size), with objects borrowed and scalars by value. The trait `TApi` (`use lean_types::prelude::*`) has the constructors (owned arguments only), getters and functional updates `with_<field>` (in place when exclusive, a copy otherwise). Enumerations are Rust enums, single-field structures are kinds over their field, computed-field types (Expr, Level, Name) construct through Lean's `_override` (lean-glue), and type parameters that are types are generics. List, Option, Prod, boxed scalars, the monads (`lean_types::monad::{CoreM, MetaM, TermM, TacticM, CommandM}`, elaborator core's `&mut` Layer handles with state guards) and Hash/Eq from Lean's instances (`HashEq`) are written by hand in lean-types. Typed calls into compiled Lean and the exports of ported functions (every symbol form) come from IR's generator (`import!`, `export!`); module initialization runs scheduled constants through the interpreter, with registrations pointing at the export symbols.
- **Writing a port** (the reference ports are being rewritten onto lean-types): translate the Lean source's bodies into safe Rust over lean-types and the monad handles. Exceptions go through Lean's catch combinators (`lean_obj::except::try_catch` and friends), never a bare `Err(_)` match. State changes go through the state guard, and calls into Lean happen only after the guard is dropped. Closures handed to Lean are `Closure::from_fn` (`Fn + 'static`, no handle captured). Do not read the generated C. Heartbeats (spec 001 FR5, deferred): Lean objects are allocated through Lean's allocator, which charges them as in Lean; a Rust loop that allocates no Lean objects charges per step (`lean_obj::charge`), so a runaway computation still hits its limit. Nothing else: no allocation mirroring or per-call matching, since parity with Lean's counts is a phase after the port.
- **Port context** (`cargo xtask port-context --module <M> [--write]`, spec 040 FR25): before porting a module, generate its context file and read it instead of grepping lean-calls, lean-types and the IR: for each declaration with compiled code, in source order, its Lean source, the export signature its ports.txt entry generates, every function its compiled code calls resolved to a ported Rust path, a lean-calls function with its typed signature or an `import!` line (specializations and lean.h inlines flagged; `BaseIO` callees return their value directly, `IO`/`EIO` ones an `EST.Out`; a task combinator — `IO.asTask`, `TacticM.par`, `wrapAsync`, ... — runs a closure you hand it on another thread, so wrap the Lean objects such a Rust closure captures in `lean_obj::Shared`, or concurrent reference counting frees them; a callee that stores a closure in a descriptor compaction serializes — `registerPersistentEnvExtension`, `registerBuiltinAttribute`, `register*Attribute`, extension descriptors — must get an exported Rust function wrapped in an `import!` pap, never a Rust closure (`Closure::from_fn`) — likewise an instance object built as a `global` port whose fields close over compiled `_lam_N` lambdas: port each lambda as an exported Rust function and build the instance from `import!` paps of them —, or incremental snapshots fail with "external objects cannot be compacted"), and the lean-types API of the types it uses. `--write` puts it in the porting crate's `port-context/<M>.md` (ignored by git); regenerate it after main moves.

- **Unit and swap** (kept from the first attempt): Lean compiles each module to one C file, and calls inside a module are direct and often inlined, so compiled callers reach a module's Rust only once every one of its *required symbols* is in Rust: those other linked code references, its initializers (`initialize_`, `runtime_initialize_`, `meta_initialize_<Module>`), and the native code of its public declarations and of their `_redArg` forms (`l_<name>`, `l_<name>___redArg` and their `___boxed` wrappers, which the interpreter tries first), plus the `___boxed` wrapper of every function it replaces (the original's would run the renamed original, a second copy of its closed terms). `cargo xtask slean` then takes the module's object out of its archive and links a copy whose Rust-defined symbols are renamed `slean_lean_<symbol>`, so its other globals still run natively; a partly covered module is reported. Rust callers use ported bodies at once. Reference every crate's entry points from the binary (slean-frontend's `legacy_entry_points` and the like) so the linker keeps them.
- **Switching and checking** (deleted Dec 13, PLAN Phase 1 #4): every port is always in use. The port switch (`SLEAN_RUST`), the cross-check against the compiled originals (`SLEAN_RUST_CHECK`) and the registrations check (`SLEAN_BUILTIN_CHECK`) went with the hybrid build: compare a port with the reference Lean through the oracle instead.
- **Quotation-built code** is ported like any other code, now: build the `Syntax` the quotation denotes (its node kinds and atoms as in the source; `SourceInfo.fromRef` of the current ref; hygiene through `MonadQuotation`, i.e. `addMacroScope` with the current macro scope and main module). When a kind is unclear, check the compiled closed constants; slean/runtime.md in the Space notes has the recipe. Monad-generic helpers are not exempt and nothing stays compiled for them: each is written as plain Rust in the caller's monad once its callers are Rust, and the all-Rust finish line needs every one still reached (`cargo xtask remaining --by-kind` counts them; `link-check --run-tests` names the ones hit).
- **Eliminators and builtin registrations are not hand-ported** (vjeux's decision, Dec 10). The compiler-generated eliminators (`casesOn`-style `ctorElim`, `.elim` and their `_redArg` forms) come from `#[derive(LeanInductive)]` on the Rust type (runtime implements it in lean-derive). Builtin registrations (builtin attributes, doc strings, declaration ranges) are attribute macros on the ported function, such as `#[builtin_term_elab(kind, lean_src = "file:line")]` with the doc string taken from its `///` comment; compiler-ir builds the macros and their registry and publishes the recipe, and owners then add the attribute to their ported builtins.
- **Derived instances.** Instances that `deriving` generates (`ToJson`/`FromJson`, `BEq`, `Hashable`, `Ord`, `Repr`, `Inhabited`, `DecidableEq` and the like, such as `Lean.Lsp.instToJsonLocation.toJson`) come from Rust derive macros (crate lean-derive) that follow Lean's deriving rules, attached to the generated types (spec 002 FR17, vjeux Dec 9). Never port them by hand.
- **Allocation idioms** (coordinator, Dec 11; slean freed about twice the reference's objects: on lean4's tests/elab/parsePrelude.lean `lean_dec_ref_cold` + `lean_del_core_other` retired 550M instructions against the reference's 208M for its dec_ref/del/free). Write ports the way Lean's compiler compiles the source: (1) hoist closed terms (names, strings, empty containers, constant paps and closures) into `closed!`/`lean_obj::LeanLazy` statics, which are persistent and never reference-counted; never build them per call (meta2: `LString::new` 1.35% and `Name.str`/`appendCore` 1.8% of instructions; 80 files define a per-call `name(&[...])` helper). (2) No per-call placeholders: a take-out update (`x.with_f(placeholder)` while the field is changed) swaps in a persistent empty value or uses the field in place, never `LArray::new()`/a fresh empty structure each time (the syntax stack's placeholders cost parsePrelude 8.7%: 2.499 G to 2.282 G instructions). (3) Drop extra references before a functional update, so `with_*` and array updates mutate in place instead of copying (`Obj::copy_ctor` 1.7–2.3%, `lean_copy_expand_array` 1%). (4) No `Vec` ↔ `LArray` round trips: build the Lean array directly (`push`, `make_mut`) instead of collecting a `Vec` and converting it (`finish_grow`/`realloc`/`from_iter` about 2% on meta2).
- **Ports that cost instructions.** When batch-check or `cargo xtask perf --rust-bisect` shows a port costing more than 2% on a lean-bench program, its owner switches its entries to `# pending` (off) at once, keeping the code, with a comment giving the cost, and adds a perf/OPPORTUNITIES.md row; no fix is attempted then (vjeux, Dec 9: "Please focus the throughput"). It comes back on in its subsystem's optimization pass, or once its callers are Rust if the cost is calls from compiled code.
- **Function hooks.** Inside a large module not yet ported, a hot function can be replaced alone through a lean-patches/ patch that makes its body call an `@[extern]` hook whose C default calls the Lean original; the hook honors its module's switch and goes away when the whole module is ported.
- **Testing a port.** Callers often inline or specialize a module's functions, so most real calls never reach its entry points: reach one through a compiled Lean function that calls it without specializing it, and write a differential test only where Lean's tests don't reach the code. Deliberately broken ports (positive controls) are for new kinds of checks or harnesses, not for each port (spec 004 DEC-3).
- **Checks and gate** (spec 004 FR1–FR3). Commit and push as often as you like with `cargo xtask push` (its pre-push builds, formats and runs the spec and unsafe checks). New ports stay switched off (`# pending` in ports.txt) until their batch, 2,000+ Lean lines or about three hours of writing, passes the landing gate once: the workspace build and Lean's tests in plain mode (`cargo xtask oracle lean-tests --landing-gate`). Check mode is a debugging tool (`--gate-check`), not part of the gate. lean-bench, Mathlib, the memory checks and ASan run after landing on the oracle (`cargo xtask batch-check`), and a batch they flag is fixed forward or switched off by its owner. Each landing appends a porting/batches.tsv row.
- **Old-style ports** (the first attempt, Dec 8: written against Lean's generated C, allocation for allocation). Each stays green and is rewritten in the new style by its owner when its subsystem comes up; its file is deleted then. Until then it counts as tier 1 (SAFETY.md), with a deadline: rewritten on lean-types, or deleted, by Dec 11 (the end of SAFETY.md's migration days). slean-core/src/legacy (olean/db): Lean.AuxRecursor, DeprecatedModule, HeadIndex, Hygiene, InternalExceptionId, LoadDynlib, Modifiers, OriginalConstKind, PrivateName, ProjFns, Runtime, ToLevel. slean-olean-abi (olean/db): Lean.Environment (partial). slean-elab/src/legacy (frontend): Lean.Elab.RecAppSyntax. slean-meta (elaborator core): Lean.Meta.DiscrTree.Basic, Main and Types, Lean.Util.InstantiateLevelParams. slean-grind (kernel): Lean.Meta.Tactic.Grind.AC.Seq, AC.ToExpr, AC.VarRename, Arith.Cutsat.VarRename, Arith.Linear.ToExpr, Arith.Linear.VarRename, Arith.Types, Arith.Util, CastLike, CheckResult, EMatchTheoremPtr, SynthInstance, Theorems, VarRename. slean-lake (build): Lake.Build.Key, Build.Trace, Config.Defaults, Config.Kinds, Config.Lang, Util.Casing, Util.Date, Util.Error, Util.Exit, Util.FilePath, Util.Name, Util.NativeLib, Util.Opaque, Util.String. Their framework, slean-leanobj's allocation-exact helpers (`compiled`'s cell reuse, `statics`' closed-term layouts, `module_init!`'s aliases), goes when its last user is rewritten. Kept for good: the swap and check machinery (`port`, `entry!`, `module_init!`), `port-sigs`, `port-skeleton` and `decl-sigs`, the panic hook, the interface tools (`interfaces`, `downstream-api`).
- **`Init` and `Std`** (vjeux, Dec 14: "build the full zero-C compiler"; spec 002 FR29, DEC-14): their declarations stay Lean, as the library everything is proved against, and their compiled code moves to Rust in slean-init, ported as any other module (ports.txt, export glue; a swapped module forwards what it does not port to its original, which stays linked until nothing reaches it). Five lanes port in parallel, each in its own module and ports.txt section (system: runtime; core_data: frontend; arith: perf-kernel; tactics: tactics; sat: perf-sat; startup: elaborator core); the owners below follow them. The end state links no Lean-generated C: the IR interpreter and JIT run what no port defines.

## Size

Lines: all lines; code: lines with code (no blank, comment or doc-comment lines).

| Part | Modules | Lines | Code |
|---|--:|--:|--:|
| Lean's implementation (`src/Lean`) | 1258 | 290278 | 188930 |
| Lake (`src/lake`) | 166 | 31995 | 19823 |
| LeanExport | 3 | 1026 | 835 |
| Init (declarations Lean, compiled code to Rust: slean-init) | 668 | 216532 | 140909 |
| Std (declarations Lean, compiled code to Rust: slean-init) | 499 | 198225 | 139751 |
| Executable drivers (`LakeMain`, `LeanChecker`, `Leanc`, `LeanIR`) | 4 | 425 | 291 |

For comparison, Lean's C++ (`.cpp` and `.h`):

| Directory | Files | Lines |
|---|--:|--:|
| `src/initialize` | 2 | 177 |
| `src/kernel` | 34 | 7556 |
| `src/library` | 37 | 5898 |
| `src/runtime` | 83 | 18062 |
| `src/shell` | 2 | 85 |
| `src/util` | 32 | 3006 |

## Main parts of the implementation

Totals per subtree of `src/Lean` (each directory with its root module, e.g. `Lean/Elab.lean`) and Lake; nested rows are included in their parent.

| Subtree | Modules | Lines | Code |
|---|--:|--:|--:|
| `Lean/*.lean (core: Environment, Expr, CoreM, ...)` | 50 | 19616 | 11169 |
| `Lean/Parser` | 18 | 8125 | 4505 |
| `Lean/ParserCompiler` | 2 | 225 | 166 |
| `Lean/Elab` | 323 | 77539 | 52124 |
| `Lean/Elab/Tactic` | 147 | 25635 | 17305 |
| `Lean/Meta` | 494 | 103620 | 68179 |
| `Lean/Meta/Tactic` | 298 | 58130 | 39771 |
| `Lean/Meta/Tactic/Grind` | 161 | 30538 | 20886 |
| `Lean/Meta/Tactic/Simp` | 35 | 7518 | 5420 |
| `Lean/Meta/Tactic/BVDecide` | 40 | 8106 | 5749 |
| `Lean/Meta/Sym` | 81 | 14752 | 9199 |
| `Lean/Compiler` | 119 | 27151 | 18528 |
| `Lean/Compiler/LCNF` | 85 | 21076 | 14264 |
| `Lean/Compiler/IR` | 14 | 4104 | 3057 |
| `Lean/PrettyPrinter` | 14 | 5273 | 3548 |
| `Lean/DocString` | 11 | 7239 | 4059 |
| `Lean/Linter` | 34 | 4030 | 2444 |
| `Lean/Server` | 45 | 13258 | 9980 |
| `Lean/Language` | 5 | 1773 | 933 |
| `Lean/Widget` | 10 | 1517 | 962 |
| `Lean/Data` | 67 | 13160 | 7388 |
| `Lean/Util` | 45 | 4094 | 2622 |
| `Lean/LibrarySuggestions` | 6 | 1001 | 560 |
| `Lean/PostprocessTraces` | 5 | 704 | 316 |
| `Lean/Cadical` | 3 | 463 | 281 |
| `lake/Lake` | 165 | 31981 | 19816 |

## Owners

Who ports what ([PLAN.md](PLAN.md), "The Rust port"), by module prefix (`OWNERS` in `xtask/src/owners.rs`).

| Owner | Modules | Code |
|---|--:|--:|
| elaborator core | 142 | 23507 |
| kernel | 150 | 20267 |
| server | 90 | 19452 |
| elab-decl | 67 | 14926 |
| runtime | 105 | 14841 |
| build | 84 | 13380 |
| tactics | 126 | 13350 |
| grind-elab | 89 | 12437 |
| tactic-do | 79 | 10384 |
| meta-match | 56 | 9833 |
| kernel perf | 86 | 9187 |
| lake-config | 95 | 9084 |
| tactic-meta | 52 | 7669 |
| docstring | 41 | 7293 |
| frontend | 40 | 7026 |
| compiler-ir | 42 | 5681 |
| elab-do | 24 | 4306 |
| IR | 23 | 3478 |
| olean/db | 33 | 2652 |
| stays Lean | 1167 | 280660 |

## Areas, in import order

Areas are directories, split while larger than 12000 code lines (`dir/*.lean`: the files directly in a split directory); `Init` and `Std` stay whole. A module's layer is its import depth: 1 + the largest layer of what it imports (`Init.Prelude` is 0). Areas are sorted by the median layer of their modules: low layers import little and can be ported first. Directories mix foundational and high-level modules, so the range matters too.

| Area | Modules | Lines | Code | Median layer | Layers | Owners |
|---|--:|--:|--:|--:|--:|---|
| `Init` | 668 | 216532 | 140909 | 46 | 0–81 | stays Lean |
| `lake/Lake/Util` | 35 | 4286 | 2722 | 75 | 1–120 | lake-config |
| `Lean/Cadical` | 3 | 463 | 281 | 77 | 74–78 | kernel perf |
| `Std` | 499 | 198225 | 139751 | 77 | 6–120 | stays Lean |
| `Lean/Data` | 67 | 13160 | 7388 | 80 | 19–136 | server 3446, elaborator core 1130, elab-decl 983, runtime 925, meta-match 904 |
| `Lean/Util` | 45 | 4094 | 2622 | 81 | 10–140 | runtime 1205, server 728, elaborator core 534, meta-match 92, tactic-do 63 |
| `Lean/*.lean` | 51 | 19669 | 11216 | 87 | 1–179 | runtime 3152, elab-do 2861, meta-match 2816, olean/db 1591, elaborator core 796 |
| `lake/Lake/Check` | 3 | 235 | 165 | 93 | 83–93 | build |
| `Lean/Compiler/*.lean` | 20 | 1971 | 1207 | 98 | 73–129 | compiler-ir |
| `Lean/Meta/DiscrTree` | 5 | 1121 | 682 | 98 | 81–106 | elaborator core |
| `Lean/Elab/InfoTree` | 6 | 1603 | 1010 | 103 | 85–125 | frontend 511, tactics 347, runtime 152 |
| `Lean/Meta/*.lean` | 79 | 23356 | 14289 | 103 | 43–176 | elaborator core 12018, meta-match 801, olean/db 745, build 725 |
| `Lean/Compiler/IR` | 14 | 4104 | 3057 | 109 | 74–115 | compiler-ir 1408, server 1374, kernel 275 |
| `Lean/Meta/ArgsPacker` | 2 | 658 | 351 | 109 | 22–109 | elaborator core |
| `Lean/Elab/Tactic/Omega` | 5 | 1901 | 1158 | 110 | 43–148 | tactics |
| `Lean/ParserCompiler` | 2 | 225 | 166 | 110 | 105–110 | runtime |
| `Lean/PrettyPrinter` | 14 | 5273 | 3548 | 111 | 77–124 | elab-decl 2099, runtime 961, tactic-meta 488 |
| `Lean/Compiler/LCNF/*.lean` | 71 | 18440 | 12579 | 112 | 77–127 | IR 3111, compiler-ir 3066, tactic-do 2372, runtime 1068, kernel 761, tactic-meta 710, meta-match 448, lake-config 397, build 345, elab-decl 301 |
| `Lean/Meta/Match` | 19 | 3789 | 2586 | 114 | 82–135 | meta-match |
| `Lean/Meta/Tactic/*.lean` | 47 | 9701 | 6079 | 114 | 82–175 | tactics 3752, tactic-meta 2167, tactic-do 160 |
| `Lean/Parser` | 18 | 8125 | 4505 | 114 | 94–123 | runtime 2417, elaborator core 1833, tactic-meta 255 |
| `Lean/DocString` | 11 | 7239 | 4059 | 115 | 64–131 | runtime 1938, server 1067, docstring 550, grind-elab 397, tactic-meta 107 |
| `Lean/Meta/Sym` | 81 | 14752 | 9199 | 119 | 53–169 | kernel perf 5405, grind-elab 3794 |
| `Lean/Compiler/LCNF/Simp` | 14 | 2636 | 1685 | 120 | 6–123 | elab-decl 599, tactic-do 506, IR 327, build 253 |
| `Lean/Meta/Tactic/Simp` | 35 | 7518 | 5420 | 120 | 101–131 | elaborator core 3265, grind-elab 2155 |
| `lake/Lake/Config` | 39 | 6534 | 3420 | 122 | 1–135 | lake-config |
| `Lean/Meta/Tactic/Cbv` | 11 | 1815 | 1287 | 124 | 100–171 | tactic-meta |
| `lake/Lake/Toml` | 13 | 2266 | 1645 | 124 | 75–130 | lake-config |
| `Lean/Widget` | 10 | 1517 | 962 | 129 | 81–147 | server |
| `Lean/Elab/DocString` | 6 | 4538 | 3367 | 131 | 117–140 | server 3227, docstring 140 |
| `Lean/Meta/Constructions` | 10 | 1814 | 1301 | 131 | 104–141 | meta-match |
| `lake/Lake/Build` | 31 | 7729 | 4850 | 132 | 76–139 | build |
| `Lean/Elab/Term` | 2 | 2366 | 1386 | 133 | 129–133 | frontend |
| `Lean/Elab/Quotation` | 3 | 943 | 686 | 135 | 134–140 | kernel perf |
| `Lean/Elab/Tactic/Do` | 31 | 4886 | 3392 | 137 | 102–150 | tactic-do |
| `Lean/Elab/Command` | 3 | 1321 | 850 | 138 | 119–139 | frontend |
| `lake/Lake/CLI` | 15 | 6524 | 4172 | 138 | 75–182 | build 4101, server 71 |
| `Lean/Elab/*.lean` | 71 | 24357 | 16089 | 139 | 81–178 | elab-decl 6228, frontend 4258, docstring 1969, grind-elab 1171, tactic-do 1032, lake-config 900, kernel perf 268, server 165, tactics 80, elab-do 18 |
| `Lean/Language` | 5 | 1773 | 933 | 139 | 95–141 | grind-elab 666, docstring 246, frontend 21 |
| `Lean/Linter` | 34 | 4030 | 2444 | 139 | 84–148 | kernel perf 769, runtime 740, tactic-meta 480, elaborator core 455 |
| `Lean/PostprocessTraces` | 5 | 704 | 316 | 140 | 139–141 | olean/db |
| `Lean/Elab/ConfigEval` | 12 | 2082 | 1258 | 141 | 3–143 | tactic-meta 674, docstring 383, elaborator core 201 |
| `Lean/Elab/Deriving` | 16 | 2477 | 1913 | 141 | 140–142 | tactics 1630, tactic-meta 283 |
| `Lean/Server` | 45 | 13258 | 9980 | 141 | 1–151 | server 6853, elaborator core 2242, meta-match 885 |
| `lake/Lake/DSL` | 14 | 1469 | 835 | 141 | 84–142 | build |
| `Lean/LibrarySuggestions` | 6 | 1001 | 560 | 142 | 140–144 | server |
| `Lean/Elab/Do` | 8 | 3733 | 2438 | 143 | 130–145 | runtime 2117, elab-do 321 |
| `Lean/Elab/PreDefinition` | 37 | 6983 | 4716 | 143 | 102–152 | elab-decl |
| `lake/Lake/*.lean` | 4 | 265 | 183 | 143 | 75–183 | server 162, build 21 |
| `lake/Lake/Load` | 11 | 2673 | 1824 | 143 | 91–148 | build 994, server 830 |
| `(drivers)` | 4 | 425 | 291 | 144 | 74–182 | build 130, kernel 114, IR 40, server 7 |
| `Lean/Elab/BuiltinDo` | 12 | 1501 | 1106 | 145 | 144–147 | elab-do |
| `Lean/Elab/Tactic/*.lean` | 54 | 10433 | 7040 | 146 | 120–177 | tactics 4963, tactic-meta 1071, tactic-do 846, docstring 160 |
| `Lean/Elab/Tactic/Conv` | 11 | 1009 | 760 | 148 | 147–173 | tactics |
| `Lean/Meta/Tactic/AC` | 2 | 254 | 203 | 148 | 147–148 | tactics |
| `Lean/Meta/Tactic/Grind/*.lean` | 68 | 15842 | 10301 | 153 | 18–168 | kernel 10200, tactics 101 |
| `Lean/Meta/Tactic/Grind/BVDecide` | 2 | 51 | 21 | 154 | 153–154 | tactics 18, kernel 3 |
| `Lean/Meta/Tactic/Grind/Order` | 8 | 1416 | 969 | 155 | 153–159 | kernel |
| `Lean/Meta/Tactic/BVDecide` | 40 | 8106 | 5749 | 157 | 92–174 | docstring 3845, build 961, kernel perf 943 |
| `Lean/Meta/Tactic/Grind/AC` | 14 | 1795 | 1383 | 157 | 64–160 | kernel 1361, tactics 22 |
| `Lean/Meta/Tactic/Grind/Arith` | 69 | 11434 | 8212 | 157 | 6–166 | kernel 6584, grind-elab 1312, tactics 316 |
| `Lean/Elab/Tactic/VCGen` | 17 | 3566 | 2013 | 168 | 109–175 | tactic-do |
| `Lean/Elab/Tactic/Grind` | 29 | 3840 | 2942 | 170 | 139–176 | grind-elab |
| `Lean/Meta/Tactic/Try` | 2 | 198 | 147 | 170 | 169–170 | tactic-meta |
| `LeanExport` | 3 | 1026 | 835 | 180 | 92–181 | kernel perf |

## Where the time goes

From [ELABORATOR.md](ELABORATOR.md) section 1, which has the method and caveats: Lean's own profiler categories and `perf` on a uniform 400-module Mathlib sample (Mathlib-400) and lean-bench's Mathlib programs. Inclusive numbers of outer functions are lower bounds.

| Area | Mathlib-400 | lean-bench Mathlib | Where |
|---|--:|--:|---|
| `Lean/Meta` core: `isDefEq` (inclusive) | ≥25.5% | ≥59.8% | `Meta/ExprDefEq`, `Meta/LevelDefEq`, ... |
| `Lean/Meta` core: type class resolution (inclusive) | ≥18.5% | ≥39.5% | `Meta/SynthInstance` |
| `Lean/Meta` core: `whnf` | 12.5% | 14.9% | `Meta/WHNF` |
| `Lean/Meta` core: `inferType` | 8.5% | 11.8% | `Meta/InferType` |
| `Lean/Meta/Tactic/Simp` (inclusive) | ≥13.2% | ≥13.4% | `simp`, `dsimp` |
| `Lean/Meta/DiscrTree` | 3.6% | 6.2% | instance and simp-lemma indexes |
| `instantiateMVars` (C++ in v4.36.0, ported) | 2.5% | 5.1% | `src/library/instantiate_mvars.cpp` |
| other `Lean.Elab.*`/`Lean.Meta.*` (exclusive) | 17.8% | 26.4% | |
| import (`Lean/Environment`, .olean) | 19.8% | 7.3% | `finalizeImport`, `mark_persistent` |
| interpreter (Mathlib's tactics, linters) | 19.4% | 18.7% | slean-ir |
| kernel (C++) | 8.7% | 3.3% | slean-kernel-lean |

The `Lean/Meta` core is the hot spot; `Lean/Elab`, the compiler, the parser and the server matter mostly for compatibility and for the build's critical path.

## The API downstream libraries use

From [`porting/downstream-api.json`](porting/downstream-api.json) (`cargo xtask downstream-api`): the declarations of Lean's implementation that Aesop 66ff77cf0c4c898799e4b94d14db55f7a02d0c5a, Batteries b4b25a3886a16daacaf6615c2eea7170a6e8f458, ImportGraph 8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0, LeanSearchClient 4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Plausible 054b228ce0ac61d767c6e71ba73a24728f191b72, ProofWidgets 2f0f3520daeac2d9310ff25b7a877a0e5cdaa203, Qq ff055a2fcc835935e0ae607339b455a5f5896b4b mention in their declarations' types and values (*value refs*: how many of their declarations) or call from compiled code (*IR refs*: how many IR declarations). A port must keep all of them callable with identical semantics. 4370 declarations are used, 2079 of them from compiled code.

| Owner | Declarations used | Value refs | IR refs |
|---|--:|--:|--:|
| elaborator core | 1065 | 40574 | 17187 |
| runtime | 999 | 45853 | 19409 |
| meta-match | 493 | 13981 | 16718 |
| frontend | 322 | 8763 | 5584 |
| tactics | 317 | 3357 | 1789 |
| elab-do | 309 | 19118 | 10628 |
| server | 282 | 2956 | 4167 |
| olean/db | 173 | 1115 | 1027 |
| elab-decl | 131 | 2380 | 2328 |
| tactic-meta | 72 | 446 | 297 |
| lake-config | 45 | 142 | 19 |
| build | 37 | 185 | 337 |
| tactic-do | 31 | 149 | 133 |
| compiler-ir | 25 | 47 | 65 |
| docstring | 20 | 117 | 35 |
| grind-elab | 18 | 149 | 74 |
| kernel perf | 17 | 43 | 27 |
| IR | 9 | 9 | 5 |
| kernel | 5 | 18 | 3 |

By area (`cargo xtask downstream-summary`; areas by defining module; data = inductive types, constructors, recursors and structure projections, from the toolchain's .olean files; *value refs only* = mentioned in downstream types and values but never called from downstream compiled code):

| area | decls | data | functions | theorems | not found | value refs only | IR refs |
|---|--:|--:|--:|--:|--:|--:|--:|
| CoreM/options/logging/MessageData/Format | 378 | 141 | 236 | 1 | 0 | 210 | 168 |
| Elab.Command | 267 | 169 | 98 | 0 | 0 | 198 | 69 |
| Elab.Tactic | 114 | 21 | 93 | 0 | 0 | 36 | 78 |
| Elab.Term | 324 | 117 | 207 | 0 | 0 | 150 | 174 |
| Environment/ConstantInfo/extensions/attributes | 523 | 241 | 282 | 0 | 0 | 320 | 203 |
| Lake | 48 | 17 | 31 | 0 | 0 | 36 | 12 |
| Meta: DiscrTree | 48 | 13 | 35 | 0 | 0 | 27 | 21 |
| Meta: Match | 30 | 20 | 10 | 0 | 0 | 21 | 9 |
| Meta: mvars/telescopes/MetaM | 418 | 126 | 291 | 1 | 0 | 192 | 226 |
| Meta: other | 162 | 55 | 107 | 0 | 0 | 69 | 93 |
| Meta: tactic API | 169 | 53 | 116 | 0 | 0 | 67 | 102 |
| Meta: type classes | 19 | 3 | 16 | 0 | 0 | 3 | 16 |
| Meta: unifier/whnf/inferType | 31 | 6 | 25 | 0 | 0 | 8 | 23 |
| Parser/syntax/quotation | 245 | 50 | 195 | 0 | 0 | 88 | 157 |
| PrettyPrinter/delab | 115 | 22 | 93 | 0 | 0 | 38 | 77 |
| Server/Widget | 126 | 49 | 77 | 0 | 0 | 80 | 46 |
| Simp (incl. simprocs) | 236 | 100 | 136 | 0 | 0 | 153 | 83 |
| core data (Expr/Name/Level/Syntax/...) | 856 | 202 | 652 | 2 | 0 | 436 | 420 |
| other | 261 | 102 | 159 | 0 | 0 | 159 | 102 |
| total | 4370 | 1507 | 2859 | 4 | 0 | 2291 | 2079 |

The 30 most referenced (*downstream declarations*: per library the larger of its value and IR counts, a lower bound of their union, summed over the libraries):

| # | declaration | downstream declarations | IR refs | value refs |
|--:|---|--:|--:|--:|
| 1 | `Lean.Expr` | 6358 | 0 | 6358 |
| 2 | `Lean.Level` | 4624 | 0 | 4624 |
| 3 | `Lean.stringToMessageData` | 4580 | 4580 | 0 |
| 4 | `Lean.Meta.MetaM` | 4097 | 0 | 4097 |
| 5 | `Lean.Expr.const` | 3635 | 0 | 3635 |
| 6 | `Lean.Expr.app` | 3395 | 0 | 3395 |
| 7 | `Lean.Expr.sort` | 3390 | 0 | 3390 |
| 8 | `Lean.Core.CoreM` | 3333 | 0 | 3333 |
| 9 | `Lean.throwError` | 3157 | 3157 | 827 |
| 10 | `Lean.Level.succ` | 3120 | 0 | 3120 |
| 11 | `Lean.Expr.const._override` | 3090 | 3090 | 0 |
| 12 | `Lean.Meta.State` | 3046 | 0 | 3046 |
| 13 | `Lean.Meta.Context` | 3035 | 0 | 3035 |
| 14 | `Lean.Meta.instMonadMetaM` | 2833 | 135 | 2833 |
| 15 | `Lean.Expr.app._override` | 2713 | 2713 | 0 |
| 16 | `Lean.MVarId` | 2298 | 0 | 2298 |
| 17 | `Lean.Core.instMonadCoreM` | 1997 | 150 | 1997 |
| 18 | `Lean.Exception` | 1959 | 0 | 1959 |
| 19 | `Lean.Elab.throwUnsupportedSyntax` | 1663 | 1663 | 469 |
| 20 | `Lean.Level.zero` | 1625 | 0 | 1625 |
| 21 | `Lean.instantiateMVars` | 1481 | 1481 | 450 |
| 22 | `Lean.FVarId` | 1424 | 0 | 1424 |
| 23 | `Lean.instMonadExceptOfExceptionCoreM` | 1377 | 48 | 1377 |
| 24 | `Lean.MessageData` | 1266 | 0 | 1266 |
| 25 | `Lean.ToMessageData.toMessageData` | 1243 | 0 | 1243 |
| 26 | `Lean.Core.instMonadQuotationCoreM` | 1222 | 24 | 1222 |
| 27 | `Lean.instToMessageDataString` | 1209 | 0 | 1209 |
| 28 | `Lean.addMessageContextFull` | 1135 | 1135 | 5 |
| 29 | `Lean.MessageData.ofFormat` | 1132 | 1132 | 228 |
| 30 | `Lean.MonadError.mk` | 1119 | 0 | 1119 |

| Area | Declarations used | Value refs | IR refs |
|---|--:|--:|--:|
| `Lean/*.lean` | 1458 | 82024 | 42904 |
| `Lean/Data` | 490 | 8316 | 9632 |
| `Lean/Meta/*.lean` | 462 | 21969 | 8779 |
| `Lean/Meta/Tactic/Simp` | 191 | 2762 | 442 |
| `Lean/Parser` | 191 | 893 | 566 |
| `Lean/Meta/Tactic/*.lean` | 163 | 837 | 705 |
| `Lean/Elab/InfoTree` | 154 | 1769 | 434 |
| `Lean/Elab/Tactic/*.lean` | 151 | 2431 | 1059 |
| `Lean/Util` | 150 | 1962 | 4283 |
| `Lean/Elab/*.lean` | 143 | 1379 | 3921 |
| `Lean/Elab/Term` | 116 | 5079 | 587 |
| `Lean/PrettyPrinter` | 115 | 4386 | 3006 |
| `Lean/Elab/Command` | 78 | 2371 | 834 |
| `Lean/Server` | 75 | 775 | 265 |
| `Lean/DocString` | 64 | 154 | 92 |
| `Lean/Elab/ConfigEval` | 63 | 593 | 863 |
| `Lean/Widget` | 51 | 277 | 69 |
| `Lean/Meta/DiscrTree` | 48 | 593 | 487 |
| `lake/Lake/Util` | 31 | 72 | 11 |
| `Lean/Meta/Match` | 30 | 35 | 42 |
| `Lean/Linter` | 25 | 233 | 656 |
| `Lean/Compiler/*.lean` | 22 | 33 | 52 |
| `Lean/Elab/Deriving` | 21 | 147 | 54 |
| `Lean/Compiler/LCNF/*.lean` | 16 | 16 | 12 |
| `Lean/Elab/DocString` | 12 | 48 | 17 |
| `lake/Lake/Config` | 11 | 67 | 6 |
| `Lean/Elab/Tactic/Conv` | 7 | 25 | 25 |
| `lake/Lake/Build` | 6 | 7 | 2 |
| `Lean/Meta/Tactic/Grind/*.lean` | 5 | 18 | 3 |
| `Lean/Elab/Do` | 4 | 11 | 0 |
| `Lean/Elab/PreDefinition` | 4 | 15 | 7 |
| `Lean/Elab/Quotation` | 4 | 12 | 3 |
| `Lean/Language` | 4 | 67 | 0 |
| `Lean/Compiler/IR` | 3 | 14 | 13 |
| `Lean/Elab/Tactic/Omega` | 1 | 1 | 1 |
| `Lean/Meta/Tactic/Try` | 1 | 11 | 0 |

The 50 most used declarations:

| Declaration | Module | Value refs | IR refs |
|---|---|--:|--:|
| `Lean.Expr` | `Lean.Expr` | 6358 | 0 |
| `Lean.Level` | `Lean.Level` | 4624 | 0 |
| `Lean.stringToMessageData` | `Lean.Message` | 0 | 4580 |
| `Lean.Meta.MetaM` | `Lean.Meta.Basic` | 4097 | 0 |
| `Lean.throwError` | `Lean.Exception` | 827 | 3157 |
| `Lean.Expr.const` | `Lean.Expr` | 3635 | 0 |
| `Lean.Expr.app` | `Lean.Expr` | 3395 | 0 |
| `Lean.Expr.sort` | `Lean.Expr` | 3390 | 0 |
| `Lean.Core.CoreM` | `Lean.CoreM` | 3333 | 0 |
| `Lean.Level.succ` | `Lean.Level` | 3120 | 0 |
| `Lean.Expr.const._override` | `Lean.Expr` | 0 | 3090 |
| `Lean.Meta.State` | `Lean.Meta.Basic` | 3046 | 0 |
| `Lean.Meta.Context` | `Lean.Meta.Basic` | 3035 | 0 |
| `Lean.Meta.instMonadMetaM` | `Lean.Meta.Basic` | 2833 | 135 |
| `Lean.Expr.app._override` | `Lean.Expr` | 0 | 2713 |
| `Lean.MVarId` | `Lean.Expr` | 2298 | 0 |
| `Lean.Core.instMonadCoreM` | `Lean.CoreM` | 1997 | 150 |
| `Lean.Elab.throwUnsupportedSyntax` | `Lean.Elab.Exception` | 469 | 1663 |
| `Lean.Exception` | `Lean.Exception` | 1959 | 0 |
| `Lean.instantiateMVars` | `Lean.MetavarContext` | 450 | 1481 |
| `Lean.Level.zero` | `Lean.Level` | 1625 | 0 |
| `Lean.instMonadExceptOfExceptionCoreM` | `Lean.CoreM` | 1377 | 48 |
| `Lean.FVarId` | `Lean.Expr` | 1424 | 0 |
| `Lean.MessageData.ofFormat` | `Lean.Message` | 228 | 1132 |
| `Lean.MessageData` | `Lean.Message` | 1266 | 0 |
| `Lean.Core.instMonadQuotationCoreM` | `Lean.CoreM` | 1222 | 24 |
| `Lean.ToMessageData.toMessageData` | `Lean.Message` | 1243 | 0 |
| `Lean.instToMessageDataString` | `Lean.Message` | 1209 | 0 |
| `Lean.addMessageContextFull` | `Lean.Message` | 5 | 1135 |
| `Lean.PrettyPrinter.Delaborator.SubExpr.getExpr` | `Lean.PrettyPrinter.Delaborator.SubExpr` | 319 | 813 |
| `Lean.MonadError.mk` | `Lean.Exception` | 1119 | 0 |
| `Lean.Expr.lit` | `Lean.Expr` | 1116 | 0 |
| `Lean.addTrace` | `Lean.Util.Trace` | 223 | 893 |
| `Lean.addMessageContextPartial` | `Lean.Message` | 2 | 1113 |
| `Lean.Meta.instAddMessageContextMetaM` | `Lean.Meta.Basic` | 1065 | 35 |
| `Lean.mkUnknownIdentifierMessageCore` | `Lean.Exception` | 0 | 1087 |
| `Lean.Option.get` | `Lean.Data.Options` | 51 | 1014 |
| `Lean.Meta.withNewMCtxDepth` | `Lean.Meta.Basic` | 286 | 725 |
| `Lean.instAddErrorMessageContextOfAddMessageContextOfMonad` | `Lean.Exception` | 944 | 36 |
| `Lean.Expr.isConstOf` | `Lean.Expr` | 340 | 595 |
| `Lean.Elab.Term.TermElabM` | `Lean.Elab.Term.TermElabM` | 893 | 0 |
| `Lean.logAt` | `Lean.Log` | 0 | 860 |
| `Lean.MVarId.withContext` | `Lean.Meta.Basic` | 166 | 657 |
| `Lean.MessageData.instAppend` | `Lean.Message` | 809 | 0 |
| `Lean.Elab.Term.State` | `Lean.Elab.Term.TermElabM` | 785 | 0 |
| `Lean.Literal.natVal` | `Lean.Expr` | 780 | 0 |
| `Lean.Elab.Term.Context` | `Lean.Elab.Term.TermElabM` | 769 | 0 |
| `Lean.Elab.addMacroStack` | `Lean.Elab.Util` | 0 | 766 |
| `Lean.BinderInfo` | `Lean.Expr` | 746 | 0 |
| `Lean.Meta.inferType` | `Lean.Meta.Basic` | 330 | 364 |

## What each area imports

The other areas each area's modules import directly, in the order above.

- `Init`: nothing
- `lake/Lake/Util`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Parser`, `Std`
- `Lean/Cadical`: `Init`, `Std`
- `Std`: `Init`
- `Lean/Data`: `Init`, `Lean/*.lean`, `Lean/Elab/Term`, `Lean/Meta/*.lean`, `Lean/Server`, `Std`
- `Lean/Util`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/InfoTree`, `Lean/Meta/*.lean`, `Lean/Meta/Tactic/*.lean`, `Std`
- `Lean/*.lean`: `Init`, `Lean/Cadical`, `Lean/Compiler/*.lean`, `Lean/Compiler/IR`, `Lean/Compiler/LCNF/*.lean`, `Lean/Data`, `Lean/DocString`, `Lean/Elab/*.lean`, `Lean/Language`, `Lean/LibrarySuggestions`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Parser`, `Lean/PostprocessTraces`, `Lean/PrettyPrinter`, `Lean/Server`, `Lean/Util`, `Lean/Widget`, `Std`
- `lake/Lake/Check`: `Init`, `Lean/*.lean`, `Lean/Util`, `LeanExport`, `Std`
- `Lean/Compiler/*.lean`: `Init`, `Lean/*.lean`, `Lean/Compiler/IR`, `Lean/Compiler/LCNF/*.lean`, `Lean/Data`, `Lean/Elab/InfoTree`, `Lean/Meta/*.lean`, `Lean/Util`
- `Lean/Meta/DiscrTree`: `Init`, `Lean/*.lean`, `Lean/Meta/*.lean`
- `Lean/Elab/InfoTree`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/DocString`, `Lean/Meta/*.lean`, `Lean/PrettyPrinter`, `Lean/Widget`
- `Lean/Meta/*.lean`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/Tactic/*.lean`, `Lean/Meta/Constructions`, `Lean/Meta/DiscrTree`, `Lean/Meta/Match`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/PrettyPrinter`, `Lean/Util`, `Std`
- `Lean/Compiler/IR`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Compiler/LCNF/*.lean`
- `Lean/Meta/ArgsPacker`: `Init`, `Lean/Meta/*.lean`
- `Lean/Elab/Tactic/Omega`: `Init`, `Lean/Elab/ConfigEval`, `Lean/Elab/Tactic/*.lean`, `Lean/Meta/*.lean`, `Lean/Meta/Tactic/Simp`
- `Lean/ParserCompiler`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Meta/*.lean`, `Lean/Parser`
- `Lean/PrettyPrinter`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/InfoTree`, `Lean/Meta/*.lean`, `Lean/Parser`, `Lean/ParserCompiler`, `Lean/Util`
- `Lean/Compiler/LCNF/*.lean`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Compiler/IR`, `Lean/Compiler/LCNF/Simp`, `Lean/Data`, `Lean/Meta/*.lean`, `Lean/Meta/Match`, `Lean/PrettyPrinter`, `Lean/Util`, `Std`
- `Lean/Meta/Match`: `Init`, `Lean/*.lean`, `Lean/Meta/*.lean`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Util`
- `Lean/Meta/Tactic/*.lean`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Elab/InfoTree`, `Lean/Elab/PreDefinition`, `Lean/Elab/Tactic/*.lean`, `Lean/Elab/Term`, `Lean/Meta/*.lean`, `Lean/Meta/ArgsPacker`, `Lean/Meta/Constructions`, `Lean/Meta/DiscrTree`, `Lean/Meta/Match`, `Lean/Meta/Tactic/AC`, `Lean/Meta/Tactic/BVDecide`, `Lean/Meta/Tactic/Cbv`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Meta/Tactic/Try`, `Lean/PrettyPrinter`, `Lean/Server`, `Lean/Util`, `Lean/Widget`
- `Lean/Parser`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/DocString`, `Lean/Elab/InfoTree`, `Lean/PrettyPrinter`, `Std`
- `Lean/DocString`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Elab/DocString`, `Lean/Elab/Term`, `Lean/Parser`, `Lean/PrettyPrinter`
- `Lean/Meta/Sym`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Meta/*.lean`, `Lean/Meta/DiscrTree`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Util`, `Std`
- `Lean/Compiler/LCNF/Simp`: `Init`, `Lean/Compiler/*.lean`, `Lean/Compiler/LCNF/*.lean`
- `Lean/Meta/Tactic/Simp`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/DocString`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Meta/Constructions`, `Lean/Meta/DiscrTree`, `Lean/Meta/Match`, `Lean/Meta/Tactic/*.lean`, `Lean/PrettyPrinter`, `Lean/Util`
- `lake/Lake/Config`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/DocString`, `Lean/Parser`, `Lean/Util`, `Std`, `lake/Lake/Build`, `lake/Lake/Util`
- `Lean/Meta/Tactic/Cbv`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/InfoTree`, `Lean/Meta/*.lean`, `Lean/Meta/Match`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`
- `lake/Lake/Toml`: `Init`, `Lean/Data`, `Lean/Parser`, `Lean/PrettyPrinter`, `Std`, `lake/Lake/Util`
- `Lean/Widget`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/InfoTree`, `Lean/Language`, `Lean/Linter`, `Lean/Server`
- `Lean/Elab/DocString`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/DocString`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/InfoTree`, `Lean/Elab/Tactic/*.lean`, `Lean/Elab/Term`, `Lean/Meta/*.lean`, `Lean/Parser`
- `Lean/Meta/Constructions`: `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Compiler/LCNF/*.lean`, `Lean/Elab/*.lean`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Meta/Tactic/*.lean`
- `lake/Lake/Build`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `lake/Lake/*.lean`, `lake/Lake/Config`, `lake/Lake/Util`
- `Lean/Elab/Term`: `Lean/Elab/*.lean`, `Lean/Elab/InfoTree`, `Lean/Elab/PreDefinition`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Parser`, `Lean/Util`
- `Lean/Elab/Quotation`: `Lean/Elab/*.lean`, `Lean/Elab/Term`
- `Lean/Elab/Tactic/Do`: `Init`, `Lean/Data`, `Lean/DocString`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/ConfigEval`, `Lean/Elab/Do`, `Lean/Elab/Tactic/*.lean`, `Lean/Meta/*.lean`, `Lean/Meta/DiscrTree`, `Lean/Meta/Match`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Parser`, `Std`
- `Lean/Elab/Command`: `Lean/Elab/*.lean`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Parser`
- `lake/Lake/CLI`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/DocString`, `Lean/Linter`, `Lean/Parser`, `Lean/PrettyPrinter`, `Lean/Util`, `LeanExport`, `Std`, `lake/Lake/*.lean`, `lake/Lake/Build`, `lake/Lake/Check`, `lake/Lake/Config`, `lake/Lake/DSL`, `lake/Lake/Load`, `lake/Lake/Toml`, `lake/Lake/Util`
- `Lean/Elab/*.lean`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/DocString`, `Lean/Elab/BuiltinDo`, `Lean/Elab/Command`, `Lean/Elab/ConfigEval`, `Lean/Elab/Deriving`, `Lean/Elab/Do`, `Lean/Elab/DocString`, `Lean/Elab/InfoTree`, `Lean/Elab/PreDefinition`, `Lean/Elab/Quotation`, `Lean/Elab/Tactic/*.lean`, `Lean/Elab/Term`, `Lean/Language`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Meta/Constructions`, `Lean/Meta/Match`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Parser`, `Lean/PrettyPrinter`, `Lean/Server`, `Lean/Util`, `Lean/Widget`, `Std`
- `Lean/Language`: `Init`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/InfoTree`, `Lean/Parser`, `Lean/Util`
- `Lean/Linter`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/InfoTree`, `Lean/Elab/Tactic/*.lean`, `Lean/Elab/Term`, `Lean/Meta/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Parser`, `Lean/Util`, `Std`
- `Lean/PostprocessTraces`: `Lean/*.lean`, `Lean/Elab/Command`, `Lean/Meta/*.lean`
- `Lean/Elab/ConfigEval`: `Init`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/Term`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Parser`
- `Lean/Elab/Deriving`: `Init`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Meta/*.lean`, `Lean/Meta/Constructions`
- `Lean/Server`: `Init`, `Lean/*.lean`, `Lean/Compiler/IR`, `Lean/Data`, `Lean/DocString`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/Deriving`, `Lean/Elab/Do`, `Lean/Elab/InfoTree`, `Lean/Elab/Tactic/*.lean`, `Lean/Language`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Parser`, `Lean/PrettyPrinter`, `Lean/Util`, `Lean/Widget`, `Std`
- `lake/Lake/DSL`: `Init`, `Lean/*.lean`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/Term`, `Lean/Meta/*.lean`, `lake/Lake/Build`, `lake/Lake/Config`, `lake/Lake/Util`
- `Lean/LibrarySuggestions`: `Init`, `Lean/Elab/Tactic/Grind`, `Lean/Meta/*.lean`
- `Lean/Elab/Do`: `Init`, `Lean/Elab/*.lean`, `Lean/Elab/Quotation`, `Lean/Elab/Term`, `Lean/Meta/*.lean`, `Lean/Parser`
- `Lean/Elab/PreDefinition`: `Init`, `Lean/Compiler/*.lean`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/Tactic/*.lean`, `Lean/Meta/*.lean`, `Lean/Meta/ArgsPacker`, `Lean/Meta/Match`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Parser`, `Lean/PrettyPrinter`, `Lean/Util`
- `lake/Lake/*.lean`: `Init`, `lake/Lake/Build`, `lake/Lake/CLI`, `lake/Lake/Config`, `lake/Lake/DSL`, `lake/Lake/Load`, `lake/Lake/Toml`, `lake/Lake/Util`
- `lake/Lake/Load`: `Init`, `Lean/*.lean`, `Lean/Compiler/IR`, `Lean/DocString`, `Lean/Elab/*.lean`, `Lean/Parser`, `lake/Lake/*.lean`, `lake/Lake/Build`, `lake/Lake/Config`, `lake/Lake/DSL`, `lake/Lake/Toml`, `lake/Lake/Util`
- `(drivers)`: `Init`, `Lean/*.lean`, `Lean/Compiler/*.lean`, `Lean/Compiler/IR`, `Lean/Compiler/LCNF/*.lean`, `Lean/Elab/PreDefinition`, `Lean/Language`, `Lean/Meta/*.lean`, `Lean/Meta/Match`, `Lean/Parser`, `Lean/Util`, `LeanExport`, `lake/Lake/CLI`, `lake/Lake/DSL`, `lake/Lake/Load`
- `Lean/Elab/BuiltinDo`: `Init`, `Lean/Data`, `Lean/Elab/*.lean`, `Lean/Elab/Do`, `Lean/Meta/*.lean`, `Lean/Parser`, `Std`
- `Lean/Elab/Tactic/*.lean`: `Init`, `Lean/DocString`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/ConfigEval`, `Lean/Elab/Do`, `Lean/Elab/DocString`, `Lean/Elab/InfoTree`, `Lean/Elab/Tactic/Conv`, `Lean/Elab/Tactic/Do`, `Lean/Elab/Tactic/Grind`, `Lean/Elab/Tactic/Omega`, `Lean/Elab/Tactic/VCGen`, `Lean/Elab/Term`, `Lean/LibrarySuggestions`, `Lean/Linter`, `Lean/Meta/*.lean`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/BVDecide`, `Lean/Meta/Tactic/Cbv`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Meta/Tactic/Try`, `Lean/Parser`
- `Lean/Elab/Tactic/Conv`: `Lean/Elab/Tactic/*.lean`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Cbv`, `Lean/Meta/Tactic/Simp`
- `Lean/Meta/Tactic/AC`: `Init`, `Lean/Elab/Tactic/*.lean`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Simp`
- `Lean/Meta/Tactic/Grind/*.lean`: `Init`, `Lean/*.lean`, `Lean/Meta/*.lean`, `Lean/Meta/Constructions`, `Lean/Meta/DiscrTree`, `Lean/Meta/Match`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Grind/AC`, `Lean/Meta/Tactic/Grind/Arith`, `Lean/Meta/Tactic/Grind/BVDecide`, `Lean/Meta/Tactic/Grind/Order`, `Lean/Meta/Tactic/Simp`, `Lean/Parser`, `Lean/PrettyPrinter`, `Lean/Util`, `Std`
- `Lean/Meta/Tactic/Grind/BVDecide`: `Lean/Meta/Sym`, `Lean/Meta/Tactic/Grind/*.lean`
- `Lean/Meta/Tactic/Grind/Order`: `Init`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Grind/Arith`
- `Lean/Meta/Tactic/BVDecide`: `Init`, `Lean/*.lean`, `Lean/Cadical`, `Lean/Data`, `Lean/Elab/ConfigEval`, `Lean/Elab/Tactic/*.lean`, `Lean/Meta/*.lean`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/AC`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Grind/BVDecide`, `Lean/Meta/Tactic/Simp`, `Std`
- `Lean/Meta/Tactic/Grind/AC`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Grind/Arith`, `Std`
- `Lean/Meta/Tactic/Grind/Arith`: `Init`, `Lean/*.lean`, `Lean/Data`, `Lean/Meta/*.lean`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Simp`, `Lean/Util`
- `Lean/Elab/Tactic/VCGen`: `Init`, `Lean/Elab/Tactic/*.lean`, `Lean/Elab/Tactic/Do`, `Lean/Elab/Tactic/Grind`, `Lean/Meta/*.lean`, `Lean/Meta/DiscrTree`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/Grind/*.lean`, `Std`
- `Lean/Elab/Tactic/Grind`: `Init`, `Lean/Elab/*.lean`, `Lean/Elab/Command`, `Lean/Elab/ConfigEval`, `Lean/Elab/Tactic/*.lean`, `Lean/LibrarySuggestions`, `Lean/Meta/Sym`, `Lean/Meta/Tactic/*.lean`, `Lean/Meta/Tactic/BVDecide`, `Lean/Meta/Tactic/Cbv`, `Lean/Meta/Tactic/Grind/*.lean`, `Lean/Meta/Tactic/Grind/AC`, `Lean/Meta/Tactic/Grind/Arith`, `Lean/Meta/Tactic/Grind/BVDecide`, `Std`
- `Lean/Meta/Tactic/Try`: `Init`, `Lean/Meta/Tactic/*.lean`
- `LeanExport`: `Init`, `Lean/*.lean`, `Lean/Data`, `Std`

