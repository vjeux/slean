**ID**: `002-port-structure` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: coordinator, frontend, IR · **Builds on**: spec 001, spec 003

# Structure of the Rust port

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's implementation (about 210k lines of Lean: elaborator, Meta, tactics, compiler, Lake, server) moves to Rust as a faithful port that mirrors Lean's modules, so it can be reviewed against Lean line by line and kept up to date release by release. Compiled Lean code (Mathlib, `Init`/`Std`, packages, Lean's own unported modules) keeps working unchanged throughout. The design record is [PORT-DESIGN.md](../../PORT-DESIGN.md).

## Terms

- **Fixed data**: a type whose fields or constructors any remaining compiled Lean code builds, reads or matches on.
- **Fixed symbol**: a symbol any remaining compiled Lean code references, including `___boxed`, `_redArg` forms, private helpers reached through specializations, and the globals holding constants.
- **Engine state**: data that never escapes to Lean code.

## Requirements

- **FR1 — Mirrored modules.** Each ported module MUST be one Rust file for one Lean file, naming its source file in a comment, with one Rust function per Lean definition under the same name (in snake case).
- **FR2 — Fixed data keeps Lean's layout.** Fixed data MUST keep Lean's memory layout, found by scanning all compiled IR, not by judgment. Rust code MUST reach it only through the generated views.
- **FR3 — Fixed symbols stay defined.** Every fixed symbol MUST stay defined with its ABI (owned or borrowed arguments, unboxed scalars) while any compiled code references it.
- **FR4 — Whole-module swaps.** A compiled module MUST leave the binary only when Rust defines all of its required symbols. A partial swap MUST fail the build.
- **FR5 — Lean's initialization order.** Built-in registrations, constants and initializers MUST run in the reference's order, since extension indices and the entry order written to .olean files depend on it.
- **FR6 — Engines in plain Rust.** Engine state SHOULD be plain Rust data. It MUST charge heartbeats as spec 001 FR5 requires and take part in save/restore with the rules of the layer it lives in.
- **FR7 — Ported from source.** *(review)* Ports MUST be written from the Lean source. No port or generator may transliterate Lean's compiled C or IR into Rust logic. Spec 003 FR1 and FR3 enforce the mechanical part: generated code is safe or macro-only glue.
- **FR8 — Order and optimization.** *(review)* Subsystems SHOULD be ported in order of profile share (type classes and the unifier first, then `simp`, then the elaborator and tactics), each getting an optimization pass, measured on Mathlib, right after it passes the results bar.
- **FR9 — Ports bind for every caller.** Every reference to a ported definition MUST bind to the Rust definition, the module's own compiled code included, except copies of the original that Lean's C compiler inlined, which MUST be reported.
- **FR10 — Checks cost the change.** Check mode MUST compare a value by a structural digest whose cost is the size of what the call changed, not of the whole value: a state is digested against the version the call started from, persistent data (an imported environment) is digested once per process, and a value is serialized in full only when sharing is compared or differences are logged word by word, and a checked call nested in a compared call runs only the side it is nested in, so nesting costs two runs, not 2^depth; the side is per thread, so a call outside any side while a comparison runs (in a task one of its runs started) runs the original alone, its nested calls included, and entry points that start tasks recursively stay linear too. Sharing never changes a digest: a small object (at most 16 nodes) the result shares with the old version is digested by its content, as a fresh equal one is; only larger shared parts are one marker. Content digests of large pure subgraphs are cached per thread: persistent data for the whole process, heap data while the check holds a reference to it (so its address is not reused and Lean code never updates it in place); under opaque tasks (FR11) a task does not keep its subgraph from the cache.
- **FR11 — Compared runs see the same heartbeat counter.** In check mode, the original's run of a compared call MUST start from the heartbeat count the port's run started from, and the caller MUST then see the original's count alone: a result that records the counter (an environment's logged extension write) otherwise differs by the port's run. Likewise what other threads change meanwhile MUST NOT make the results differ: a ref or thunk both results reach is digested once for both, and tasks digest as running (a task each run made finishes by timing), as do promises (an `IO.CancelToken`'s: each run makes its own).
- **FR12 — Check mode samples calls.** Check mode MUST compare a sample of each checked function's calls: by default the first 100, then every 100th (`SLEAN_RUST_CHECK_SAMPLE=first,every`, or `all` for every call). A call not sampled MUST run the original alone, nested ported calls included, since check mode returns the original's results anyway.
- **FR13 — Check mode skips the imports.** Check mode MUST compare only calls made once a command has begun elaborating, not while the header's imports and the module initializers run (each test replays thousands of extension entries there), unless `SLEAN_RUST_CHECK_IMPORTS` is set (for a designated test).
- **FR14 — What check mode leaves out.** State digests MUST leave out Lean's caches, which are transparent by design and whose entries depend on what else ran: exactly `Core.State.cache` and `Meta.State.cache`, recognized by the shapes of the state and of the cache structure in that field. A closure built from a Rust function (`Closure::from_fn`, `from_monadic_fn`) where the original has a compiled lambda (a port's `MessageData.ofLazyM`) MUST digest by its remaining arity only, and then so does every closure of that compared pair; two compiled closures are still compared by contents. Nothing else is left out.
- **FR15 — Compiled callers pass every argument.** A module whose functions Rust replaces MUST be compiled with those functions declared weak (`#pragma weak`), so that its own compiled callers assume nothing from the original's body: compiled against it, clang leaves an argument the original ignores undefined at the call site, and the Rust definition, which every caller binds to (FR9), would read garbage there. The build MUST fail if a replaced function comes out strong. In an AddressSanitizer build the weak step MUST also leave the module's replaced zero-initialized globals uninstrumented (an ignorelist): their storage is dead once Rust's global is the one every caller binds to, and instrumented, it registers with ASan under the Rust global's name, an odr-violation in every process. The weak step MUST use the main compile's compiler and flags (a bare compiler name resolves on `PATH` past Lean toolchains, whose clang has no system headers), and a failed build MUST leave no toolchain behind for the oracle to run.
- **FR16 — Closed terms stay shared.** A port MUST build the values its Lean source holds as closed terms (constant names, strings, and expressions built only from literals such as `mkConst ``Nat` or `natAddFn`) once per process (`lean_obj::LeanLazy`, outside the heartbeat budget), one per distinct term as Lean's closed-term cache does, and return those objects on every call, so the sharing of its results (`Expr.numObjs`, pointer-equality fast paths) is the reference's.
- **FR17 — Derived instances come from derive macros.** *(review)* The instances Lean's `deriving` generates in Lean's implementation (`BEq`, `Hashable`, `Ord`, `Repr`, `Inhabited`, `DecidableEq`, `ToJson`, `FromJson` and any other class it derives) MUST be produced by Rust derive macros that follow Lean's deriving handlers' rules (field order, JSON keys and optional fields, error messages, `Repr`'s layout), attached to the generated types. They MUST NOT be ported by hand.
- **FR18 — Compiler-generated eliminators come from a derive macro.** *(review)* The `ctorElim` and per-constructor `elim` definitions Lean generates for every inductive type (Lean/Meta/Constructions/CtorElim.lean) MUST be exported by a Rust derive macro (`#[derive(LeanInductive)]`) attached to the type's Rust definition: each export applies its continuation to the constructor's fields, as the Lean definition does. Ported code eliminates with `match`. They MUST NOT be ported by hand, and no tool reads Lean files or compiled code to produce their behavior; their export wrappers take the ABI (erased and borrowed parameters) from the IR signature, like every port's glue (FR2).
- **FR19 — Built-in registrations are attributes on the ported function.** *(review)* What Lean's builtin attributes register at startup for a declaration (`@[builtin_term_elab]`, `@[builtin_tactic]`, `@[builtin_command_elab]`, `@[builtin_simproc]`, `@[builtin_init]` and the others, together with the builtin doc string and declaration ranges) MUST be written as an attribute macro on the ported Rust function, e.g. `#[builtin_term_elab(anonymousCtor, lean_src = "Lean/Elab/BuiltinNotation.lean:43")]`, with the doc string taken from the function's `///` comment. The macro adds an entry to a registry the linker collects across crates, and startup registers every entry in Lean's order. The registry's unsafe parts live in the tier-1 core (SAFETY.md). Whoever ports a function adds its attribute.
- **FR20 — Configuration elaborators run through one shared implementation.** *(review)* The elaborators Lean's `declare_config_elab`, `declare_term_config_elab`, `declare_core_config_elab` and `declare_command_config_elab` commands generate, with the `EvalConfigItem` setters `def_eval_config_item` builds for them, MUST run through one Rust implementation (slean-elab's `config_eval::engine`). It ports the macros' expansion once (`mkTrie`, `visitStruct` and `assemble` of Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean, `mkElabConfigCmd` of Builtins.lean) and is driven by the configuration structure's descriptor, which `#[derive(LeanConfig)]` (lean-derive) emits for its lean-types view: lean-abi-gen's derive_attrs attaches the derive to the `S` of every `EvalConfigItem S`, `EvalExpr S` and `EvalTerm S` constant and, transitively, to the inductive types its fields mention (lean-types implements the base types of Instances.lean by hand), and marks `config_unsupported` a type Lean's deriving handler rejects. The handler trie is built from the descriptor at the structure's first use and its matcher runs per configuration item; nothing about the structure is read from the elaborating file's environment. Nobody hand-ports a generated elaborator, its `evalConfigItem` or their closures, and nothing is read from the compiled IR. A `where` clause's `omit` list is data; its `option key := …` handlers are code of the configuration's module, ported with that module as closures the implementation calls. A structure with a field type the implementation does not cover (an instance written by hand outside Instances.lean) keeps its compiled elaborator until the implementation covers it.
- **FR21 — One reading of the port switch.** `SLEAN_RUST` MUST be read the same way by every switch that honors it (slean-leanobj's entry points and olean-abi's hooks): comma-separated items, each `all`, `none` (nothing so far), a module name, or `-M` (not module `M`), so `all,-M` is every port but `M`. A value other than `all` or `none` costs a set lookup at every entry-point call, so a port's cost is measured between two values of one form (spec 040 FR35), never against the default.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask porting` | CI |
| FR2 | `xtask abi-gen`; `xtask abi-selftest`; `xtask layout-fields` | unit |
| FR3 | `xtask abi-gen`; `xtask abi-selftest` | unit |
| FR4 | `xtask slean` | integration |
| FR5 | `xtask abi-gen`; `oracle lean-tests` | unit, integration |
| FR6 | `oracle heartbeats`; `oracle lean-tests` | integration |
| FR7 | `review: no port or generator emits logic transliterated from compiled C or IR (raw reference counting, closure construction or compiled control flow outside spec 003's glue)` | review |
| FR8 | `review: each subsystem's optimization pass lands with same-machine Mathlib numbers` | review |
| FR9 | `xtask port-reach --check` (no reference to a ported original; lists inlined copies); `xtask record-added` (each def, theorem and structure command records the constants it adds, through registerConstAdded reached from addDeclCore inside Lean.Environment) | integration |
| FR10 | `digests_cost_the_change`; `nested_checked_calls_run_one_side`; `calls_in_tasks_of_a_compared_call_run_one_side` | unit |
| FR11 | `sharing_does_not_change_the_digest` (a pending and a finished task, promises); `refs_in_states_are_digested_once_per_pair`; `oracle lean-tests --landing-gate --gate-check Lean.AuxRecursor` (markAuxRecursor's results with compiler.postponeCompile off: tests/compile/arity_bug1.lean and 41 other items) | unit, integration |
| FR12 | `check_mode_samples_calls_per_function` | unit |
| FR13 | `check_mode_skips_the_imports` | unit |
| FR14 | `caches_are_not_compared`; `sharing_does_not_change_the_digest` (closures); `rust_closures_are_recognized` | unit |
| FR15 | `bare_cc_skips_lean_toolchains`; `asan_ignorelist_leaves_replaced_globals_uninstrumented`; `xtask slean` (fails when a replaced function is strong in its module's recompiled object, and removes the previous toolchain first); `oracle lean-tests` in check mode on tactics' modules (casesRec: compiled mkInitialTacticInfo passed getUnsolvedGoals 4 undefined registers before the fix) | integration |
| FR16 | `oracle slean-tests` (tests/lean/meta/closed_terms_shared.lean: object counts of what mkNatLit, Literal.type, the Nat and Int builders and the logic builders return; tests/lean/env/closed_constants.lean: the values of slean-env's global ports, autoParam syntax and instances' defaults among them, printed as the reference prints them) | integration |
| FR17 | `review: derived instances come from lean-derive's macros, none hand-ported`; lean-derive's tests comparing each derive's output with compiled Lean's on sample values; `oracle lean-tests` | review, unit, integration |
| FR18 | `review: ctorElim/elim exports come from #[derive(LeanInductive)], none hand-ported`; the derive's tests applying each export to sample constructors against compiled Lean; `oracle lean-tests` | review, unit, integration |
| FR19 | `review: builtin registrations are attributes on ported functions`; lean-obj `entries_are_found_by_module_declaration_and_kind`, lean-obj-macros `boxed_symbols_mangle_like_lean` and `doc_strings_join_the_doc_lines`, xtask `builtin_registrations_are_read_from_init_entry_names`; `oracle lean-tests`, also run with SLEAN_BUILTIN_CHECK=1 (each converted doc string and declaration range compared with what the original registered, the original run first) | review, unit, integration |
| FR20 | `review: configuration elaborators call config_eval::engine, none hand-ported`; `oracle slean-tests` (tests/lean/elab/config_elab.lean: solve_by_elim, apply_rules, try?, simp, dsimp, simp_all and decide configurations against compiled Lean's: values observed through what the tactics then do, the key matcher's and evaluators' errors, omitted fields, explicit and wildcard handlers, the whole-structure config key); `oracle lean-tests` | review, integration |
| FR21 | `port_switch_reads_exclusions` | unit |

## Decision log

### DEC-1 — Faithful port, mirrored modules

The surest way to identical results is to translate the same algorithms, as TypeScript's port to Go did. Rejected: a module-swap approach that matched Lean's compiled C (agents spent 5–15% of their time on logic); machine translation (keeps the compiled form, isn't maintainable). Dec 8, 2026.

### DEC-2 — Lean's layout where Lean code can see the data

User code builds, reads and receives Lean's data at every layer (2,951 quotations in Mathlib, its own `Meta.State` cells, 2,079 compiled call sites into Lean's implementation), so converting at a boundary would cost more than it saves and break object identity. Representations change later, once slean compiles all Lean code itself. Dec 8, 2026.

### DEC-3 — Port by profile share, optimize right after

A port by itself doesn't make slean faster, and before its optimization pass it can make it slower. On typeclass-grh, today's ports cost 8.9% more instructions than the compiled originals, and the Meta core batch another 29%: Rust code that updates the metavariable context, name generator and caches while a second reference is alive copies the state on every update. The speed comes from the optimization pass on each subsystem, so ordering by profile share brings the gains earliest, and spec 004's per-batch instruction deltas flag a port that costs more than 2%. Dec 8, 2026.

### DEC-4 — Everything in Rust

vjeux, Dec 8: "I asked to rebuild the whole project in rust." The whole implementation moves to Rust: the parser, elaborator, Meta, tactics, compiler, Lake, server, pretty printer and linters, not only Lean's C++ half. `Init`, `Std` and user code stay Lean, compiled and run by slean. Dec 8, 2026.

### DEC-5 — Init and Std

vjeux asked whether `Init` and `Std` should move to Rust too (Dec 8). Their declarations stay Lean: proofs are checked against their exact definitions, and Mathlib refers to them by name. The executable code of their hot functions MAY move to Rust by replacing compiled symbols, as Lean already does for `Nat` and `Array`. A profile of 40 Mathlib modules put that at 3% of cycles or less, so it is deferred. Dec 8, 2026.

### DEC-6 — Internal code is free; Lean's ABI only at the boundary

vjeux, Dec 8: "most of this is not exposed to the user code. So we shouldn't care about ABI and can just use whatever rust we want." Agreed for internal code: about 91% of Lean's implementation is internal to its subsystem and is written as idiomatic Rust. Lean's layouts and symbols are kept only where remaining compiled Lean code touches them (FR2, FR3), as found by IR scans. Dec 8, 2026.

### DEC-7 — Pilots before scaling

Agreed with vjeux on Dec 8 ("do this ordering tweak and start the work", then "do it" for SAFETY.md). Before porting at scale, five pilots on the hardest kinds of file are ported on the safe API (spec 003): `SynthInstance`, a monad-generic module, an extension-table module, a parser grammar module and a `grind` solver file. Their measured rates set the estimate. Porting resumes crate by crate as each crate compiles under spec 003 FR1. Dec 8, 2026.

### DEC-8 — Ported definitions bind for every caller

In a module with ported definitions, the original definitions are weakened and kept under `slean_lean_<sym>` aliases rather than renamed. Every reference to a ported definition, the module's own compiled code included, therefore binds to the Rust definition, and forwarders reach the original through its alias. Renaming had left the module's internal calls on the originals (276 references in Lean.Environment alone), so ported hooks such as dependency recording never ran on internal paths. Copies of an original that Lean's compiler inlined still run the original. Dec 8, 2026.

### DEC-9 — Porting comes first

vjeux, Dec 8, on ways to go faster: the fast-kernel performance track pauses and its agent ports (`Lean.Meta.Sym`, its share in PORTING.md); no Lean-to-Rust translator (DEC-1 stands); the number of agents stays as is. vjeux, Dec 9: "let's keep the port going for now, but can you keep track of all the optimization opportunities somewhere": newly found optimization opportunities are recorded in perf/OPPORTUNITIES.md instead of started, and taken up in their subsystem's optimization pass (DEC-3) or after the port. Dec 9, 2026.

### DEC-10 — Derived instances through Rust's derive

vjeux, Dec 9, asked whether the hundreds of derived instances in Lean's implementation should come from a generator or be ported by hand: "doesn't rust have the same concept?", then "Yes" to Rust derive macros that follow Lean's deriving rules (FR17). This is Rust's own mechanism applied to slean's types, not a Lean-to-Rust translator (DEC-9). Dec 9, 2026.

### DEC-11 — Eliminators and builtin registrations through Rust attributes

vjeux, Dec 10, asked "What would be the idiomatic rust way to do that?" about the 1,943 compiler-generated eliminators and the ~2,700 startup registrations (builtin attributes, doc strings, declaration ranges), which have no Lean source of their own, and answered "Go for it" to the proposal: a derive macro on each type's Rust definition for the eliminators (FR18), and an attribute macro on each ported function for its registrations, collected by the linker and registered at startup (FR19). Like DEC-10, this is Rust's own mechanism applied to slean's code, not a generator reading Lean files or compiled code. Dec 10, 2026.

### DEC-12 — One configuration elaborator

The coordinator, Dec 10, on the generated configuration elaborators (`elabConfig` and its `evalConfigItem` per `declare_config_elab`, 17 in Lean's own sources), which several tracks were reaching at once: "Nobody is building it. Write it as you propose: one shared Rust implementation in slean-elab next to config_eval, the macro's semantics ported once from its Lean source (`declare_config_elab`'s expansion logic), driven by a per-structure field descriptor. Ideally the descriptor comes from a derive on the config structure's Rust type, in the spirit of spec 002 DEC-10/DEC-11; no per-structure hand ports and nothing read from IR." (FR20). The coordinator told vjeux, who did not object. The descriptor is the environment's own declaration of the structure rather than a derive: the macro reads that declaration at elaboration time, so reading it the same way gives the generated code's handlers without a second description to keep in sync, and covers structures that have no Rust type.

The first gate with every user on showed why that is not enough: compiled code carries its trie, but the environment of the file being elaborated need not contain the structure (1,143 of Lean's tests failed: their files do not import the modules declaring `Simp.ConfigWithOptions`, `DSimp.ConfigWithOptions` or `SolveByElimConfig`, yet an Init-only file still runs `simp`, for instance through `decreasing_tactic`). The coordinator then chose the derive (Dec 10): `#[derive(LeanConfig)]` in lean-derive, attached by derive_attrs to the structures of the `EvalConfigItem` constants and their field types, emitting the static descriptor the engine reads; until it lands only Init's structures (`Try.Config`, `DecideConfig`) use the engine. With the derive in place every generated elaborator runs on the descriptors: a trivial structure (`Simp.ConfigCtx`, `NormCastConfig`, `LiftLetsConfig`, the same object as their only field) takes its field's descriptor under its own name.
