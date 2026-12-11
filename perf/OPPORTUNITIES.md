# Optimization opportunities

Speedups we know about but aren't working on yet. Porting comes first (spec 002 DEC-9). Each entry gets picked up during its subsystem's optimization pass (spec 002 DEC-3) or after the port. When you find an opportunity and don't act on it, add a row here in the same commit. When one lands, delete its row: git keeps the history.

Columns:
- **Evidence**: *measured* means our own numbers; *claimed* means a source's numbers we haven't reproduced.
- **Constraint**: the compatibility rule the change must respect (spec 001).

## Runtime (`lean.h`, slean-rt)

| Opportunity | Evidence | Constraint | Owner, when |
|---|---|---|---|
| Switch on the derived `BEq`/`Hashable` of the one-field structures `FVarId`, `MVarId` and `LevelMVarId` (12 lines `# pending (perf: …)` in slean-data/ports.txt) | measured Dec 10, instructions:u, best of 3, same machine: on vs off +2.41% on tests/elab/librarySearch.lean, +1.44% try_user_suggestions, +0.95% grind_ematch1, +0.86% grind_cutsat_div_mod; the cost is compiled callers (hash maps keyed by these ids) going through the export glue for a one-line function | the 2% rule; they can go on once their hot callers are Rust (a direct Rust call) or the glue gets a cheaper path for such leaf functions | olean/db, after the callers move |
| Inline `Name` equality: pointer equality, `Name.anonymous` and differing hashes decided inline | claimed: only 3.7M of 33.2M comparisons still call the runtime when compiling `Lean.Elab.App` ([mizchi/lean4#1] §3) | none (object code only; emitted C unchanged) | runtime, after the port |
| Inline `ST.Ref` get/take/put for references not shared between threads | claimed: 655M instructions of out-of-line calls compiling `Lean.Elab.App` ([mizchi/lean4#1] §3) | none | runtime, after the port |
| Inline `Array.push` and `ByteArray.push` fast paths (exclusive, spare capacity) | claimed: 30% of an LZ77 kernel, 15% of lean-zstd ([mizchi/lean4#1] §1.5, §7) | none | runtime, after the port |
| Reference counting and freeing | measured: object freeing is 18% of typeclass-grh cycles; `lean_dec_ref_cold` is 20% of a decide-heavy proof | heartbeats (deferred, spec 001 FR5) | runtime and porters, optimization passes |
| `lean_mark_persistent` push-time filter | measured: 2–3% of import on v4.35.0 (vjeux/lean4 `perf-master` de1fd18) | none | runtime, after the port |
| `lean_containers::name::quick_cmp`/`quick_cmp_aux` (the `Name.quickCmp` of every `NameMap`/`NameSet` lookup): decide more without building `NameView`s or comparing strings | measured (perf, ports on vs `SLEAN_RUST=none`, same binary): core/simp 783 samples (2.4%) + 242 in `quick_cmp_aux`, core/grind 265; `phash_map::find_entry_obj` 475 (simp) and 69 (grind) | none (the same order as `Name.quickCmp`) | runtime, after the port |
| PGO build of slean | measured: 9–11% wall/CPU on v4.35.0 for Lean's C++ (vjeux/lean4 c5d4014); fast kernel: −1 to −3.5% instructions, cycles flat | none | build, after the port |

## Overhead of ported code

| Opportunity | Evidence | Constraint | Owner, when |
|---|---|---|---|
| Generated views and name equality: `Kind::view` builds the full enum view of an object per match, and lean-types' `hash_eq::name_beq` compares names through views (the call sites' side is the row above for whnf/isDefEq/inferType) | measured, ports on against `SLEAN_RUST=none` (perf/results/2026-12-09-ports-profile/): core/grind `Expr::view` 675 samples (2.7%), `name_beq` 363, `Name::view` 80; core/simp `Expr::view` 403, `Name::view` 312 | none | IR (lean-abi-gen's view generator), optimization pass |
| Crate dependencies that mirror Lean's import graph, so hot paths call Rust directly and can inline across modules | measured: slean-elab and slean-pp don't depend on slean-meta, and slean-meta doesn't depend on slean-data or slean-env (where `Expr`, `Level`, `LocalContext` and `Environment` are ported), so those calls can only go through C | none | coordinator with owners, optimization passes |
| Release builds without the per-call port switch and check plumbing in every export (`port::enabled`, `port::checked`, a closure per call) | per call: two lazy-static reads and an indirect call; matters for tiny accessors called from compiled Lean | needs the switches kept in development builds | IR, after the port |
| Detect copy-on-write of state objects (a `make_mut` that copies a Meta, Core or grind goal state field) in debug builds, reported per export by batch-check | measured: one such pattern cost +29% on typeclass-grh; reads that clone a state field: elab 22, sym 14, pp 7, meta 5, grind 5 (not all harmful) | none | oracle |
| Typed values instead of untyped `Obj` where the type is known | `Obj` mentions: slean-data 1,261 (generic containers), slean-tactic 396, slean-elab 229 | none | owners, optimization passes |
| Take state fields instead of cloning them (`modifyMCtx`, `modifyEnv`, `mkFreshId` cloned and made every update copy-on-write) | measured: fixing it took typeclass-grh from 509.7 G to 413–426 G | none | every porter: check for it in each port |
| Elaborator ports: find the callers of `lean_obj::Obj::copy_ctor` (a `with_*` update on a shared object: a clone of a state or context object alive across the update) and the cost of `slean_elab::info_tree::basic::substitute` | measured (IR, ports on vs `SLEAN_RUST=none`, same binary, perf sample deltas): `copy_ctor` 823 samples in core/simp (2.6%, the top delta) and 300 in grind; `info_tree::basic::substitute` 100 in grind; `Nat::to_u64` 59 in grind | none | frontend, optimization pass (`perf report -g` names the callers) |
| Re-port the hot accessors that went back to compiled code (241 in slean-data, 39 in slean-env: `Expr`, `Level`, `ConstantInfo`, `LocalDecl`/`LocalContext` lookups, and `MetavarContext.addExprMVarDecl`/`addLevelMVarDecl`) once their callers are Rust | measured: as Rust behind C exports they cost more than the compiled originals (the two `MetavarContext` adds: +24 G instructions on typeclass-grh, one persistent-map insert per metavariable) | none | olean/db, once callers are ported |
| Compiled callers of `Expr.foldConsts`/`getUsedConstants` inline `foldUnsafe` and run the compiled private `FoldConstsImpl.fold.visit`, so the Rust `foldConsts` never runs for them | measured: `fold.visit` is 2.7% of core/simp instructions with all ports on (4.2% with ports off), b12 tree | a Rust `fold.visit` must return its `FoldM` state (`PtrSet`, `NameHashSet`) in Lean's layout, so the gain needs the callers ported or a Rust entry for them | olean/db with the callers' owners, optimization passes |
| `SLEAN_RUST=<list>` looks up a set on every call | measured: ~36 G on typeclass-grh (only when the variable is a list) | none | frontend: a per-entry flag |
| Lean.MetavarContext and Lean.LocalContext ports cost more than the compiled originals on elaboration-heavy files | measured: core/structural (elab) 125.3 G at 2746a52f vs 117.7 G at 15967573; `perf --rust-bisect --filter core/structural --mode elab` at d886263f: Lean.MetavarContext +9.23 G, Lean.LocalContext +3.17 G (every port on 129.0 G, off 106.5 G); batch 15 fixed MkBinding's per-binder array copies and the LocalContext/PersistentArray copy-on-write updates: core/structural 146.01 → 133.76 G on c9c03071 (`cargo xtask perf`); what remains needs a new `--rust-bisect` | none | olean/db, optimization pass |
| Ported modules that cost more than their compiled originals (per-module A/B on one binary: `SLEAN_RUST=<every ported module but M>` against `<every ported module>`, instructions) | measured (Dec 9, batch 13 tree): Lean.CoreM +695 M on core/simp and +111 M on core/grind (the `instantiateTypeLevelParams` cache lookup is 0.82% of simp samples against 0.56% compiled, `saveState` 0.14% against 0.01%: the CoreM export entry costs more than these bodies); Lean.Environment +473 M / +683 M (the `find?` path is 3.9% of simp samples against 2.7%); Lean.Data.PersistentArray +274 M / +89 M; Lean.MetavarContext +152 M / +11 M; Lean.LocalContext +8 M / +163 M; Lean.Data.PersistentHashMap +11 M / +69 M; Lean.Util.Recognizers +80 M on simp. Net wins on the same runs: Lean.ReducibilityAttrs −2.8 G / −1.2 G, Lean.Expr −1.1 G / −1.3 G, Lean.EnvExtension −0.15 G / −1.1 G | none | olean/db: CoreM's small state operations back to compiled code in the next batch; the others function by function, Environment optimization pass |
| Lean.Data.PersistentHashMap's ports (all 44 entries, slean-data data/persistent_hash_map.rs) switched off for performance, code kept | measured: `perf --rust-bisect` on core/grind and mathlib/typeclass-grh at cd2d7ada (oracle, Dec 10): Lean.Data.PersistentHashMap +6.07 G against its compiled original, the second-largest single cost (all ports together +43 G: 489.20 G on, 446.24 G off) | none | olean/db, optimization pass: the lookups and inserts behind C exports cost more than the compiled bodies their callers inline around |
| Port entries `# pending` in ports.txt for performance (kept in Rust, switched off while their callers are compiled; switch them on when the callers are Rust and the calls direct): slean-env `Lean.Core.instantiateTypeLevelParams`, `instantiateValueLevelParams`, `saveState`, `SavedState.restore`, `getMessageLog`, `setMessageLog`, `resetMessageLog`, `getAndEmptyMessageLog`, `Lean.logMessageKind`, `Lean.Environment.find?`, `findAsync?`, `findConstVal?`, `contains` | measured: with them on, Lean.CoreM cost +695 M on core/simp against compiled code (per-module A/B, batch 13 tree): the CoreM export entry costs more than these bodies; the four Environment lookups on cost +0.84 G on core/simp, +0.65 G on core/grind, +0.42 G on core/structural (`cargo xtask perf`, one base): compiled callers then hit their map₁ in compiled code | none | olean/db, once the Meta and elaborator callers are Rust |
| The ported Lean formatter (slean-pp) on large syntax: arrays shared while pushed and set copy each time (`lean_copy_expand_array`, `LArray::push`/`set`, freeing), quadratic in the output | measured: `lake translate-config -f lakefile.toml lean` of a 20,000-option `lakefile.toml` takes 69 s vs 15 s for release Lake (perf: 28% freeing, 33% `LArray` push/set, 10% `lean_copy_expand_array`, 6% `category_parser_formatter`; the TOML side, toml to toml, is at parity: 1.0 s vs 1.1 s after start-up) | none | runtime (slean-pp), optimization pass |

## Elaborator and Meta

| Opportunity | Evidence | Constraint | Owner, when |
|---|---|---|---|
| Postponed problems retried on every progress step: wake them only when a metavariable they wait on is assigned | measured: 292k identical type class queries = 40 of 73 s in one grh-compact file (StickelbergerInteger) | answer order (FR7); a stuck-query cache broke proofs four times on v4.35.0, so this needs a design that changes no outcome | elaborator core, after the port |
| Type class, simp and defeq caches keyed by interned ids and kept across declarations | v4.36 already keeps the type class cache across commands (~12% on Mathlib per its notes) | same as above | elaborator core, after the port |
| Fresh metavariable ids, `instantiateMVars`, level assignments | measured on typeclass-grh: 3%, 5.6% and 1.8% of cycles | none | elaborator core, Meta optimization pass |
| Lazy universe metavariables (lean4#16132) | measured: under 1% on typeclass-grh | changes printed `?u.N` indices unless ids are reserved (FR1) | elaborator core |
| Rust `Meta.Tactic.Intro` (intro/introN) costs more than the compiled original on structural recursion elaboration | measured: +0.78 G on core/structural (0.5% of 149 G with every port on) at 49ad6625, `perf --rust-bisect --filter core/structural --mode elab`; under the 2% rule, so it stays on | none | tactics, optimization pass |
| Inlinable `BEq`/`Hashable` for `FVarId`/`MVarId`/`LevelMVarId`; inlined `Expr`/`Level` cached-data accessors | claimed: 1.2% and 248M instructions compiling `Lean.Elab.App` ([mizchi/lean4#1] §4) | none | elaborator core, olean/db |
| Environment lookups: inline `findAsync?`, borrow the environment in constant and extension-state lookups, prefix search for asynchronous constants without allocating | claimed: 115M, ~0.6%, 478M → 273M ([mizchi/lean4#1] §4) | the PR's `findLongestPrefix?` fix changes which constants are found: keep v4.36.0's behavior | olean/db, Environment optimization pass |
| `KeyedDeclsAttribute.addBuiltin` in constant time | claimed: 70M instructions at the start of every process ([mizchi/lean4#1] §4) | none | frontend |
| Fresh pointer sets and `forEachWhere` caches instead of copying a shared empty one | claimed: ~0.5% of `Init.Data.List.Lemmas` ([mizchi/lean4#1] §4) | none | olean/db |
| `getFunInfo` `collectDeps` and the unused-section-variables linter walk shared terms once per path | measured: 2080 s → 61 s and 56 s → under 1 s on real projects with byte-identical .olean files; fixed on Lean master (lean4#17021), not in v4.36.0 | none (outputs identical) | elaborator core, frontend: port the fixed algorithm |
| Reader-context copies per derivation (`withIncRecDepth`, `withTransparency`, `withConfig`, `withInferTypeConfig` copy `Core.Context`/`Meta.Context`/`Config`): fewer copies, or hot fields outside the Lean objects | measured on core/Simp: ~20M copies, `Obj::copy_ctor` 4.3 G instructions self (~200 each: field retains are atomic on contexts shared between threads); a thread-local derived-context cache was 1.8% worse | compiled callees read the Lean contexts | elaborator core, Meta optimization pass |
| `environment_find_q` reads `map₁` through generated accessors and `HashMapExt`: call slean-env's native `find?` | measured on core/Simp: 2.3 G self vs 0.56 G for slean-env's `find_q` with the same lookups; IR's perf record (ports on against `SLEAN_RUST=none`, same binary): 596 samples (1.9% of the run) in `environment_find_q` plus 871 in slean-env's `find_async_core`/`find_found` under it, the largest item on the whnf path | none | elaborator core, Meta optimization pass |
| `whnfCore`, `isDefEqQuick` and `inferType` match on full generated views (`Expr::view` 2.7 G on core/Simp): tag tests and single-field accessors on the hot paths | measured: `whnf_core_go` closure 2.5 G, `Expr::view` 2.7 G self on core/Simp; IR's perf record: `whnf_core_go` closure 456 samples on core/simp, 71 on core/grind | none | elaborator core, Meta optimization pass |
| `getUnfoldableConst?` looks the constant up and reads its reducibility status on every call: one lookup returning both, or a per-name cache valid for an environment | measured (IR's perf record, core/simp): `get_unfoldable_const_q` 278 samples | the reducibility status can change within a file (attributes): a cache keys on the environment | elaborator core, Meta optimization pass |
| `DiscrTree` `getKeyArgs` builds the argument array of every visited term: push the arguments straight onto the todo stack | measured (IR's perf record, core/simp): `discr_tree::main::get_key_args` 226 samples | none | elaborator core |
| `level_params` `Ilp::visit` (instantiateLevelParams) caches every subterm: skip subterms without level parameters before the cache | measured (IR's perf record, core/grind): 66 samples | none | elaborator core |
| SimpTheorems' import path (addSimpEntry and the three updates it calls, run for every imported simp lemma) still costs more in Rust than compiled; the in-place updates (fields moved out before the update) removed most of it, and the rest is likely the export crossings and the Rust PersistentHashSet/`Origin` hashing per entry | measured: +2.03 G on mathlib/startup (15.4 G) at d886263f (`perf --rust-bisect --filter mathlib/startup --mode elab`); after the in-place updates +0.39 G: 14.05 vs 14.44 G instructions with every other port listed in SLEAN_RUST (`perf stat`, SLEAN_IMAGES=0, same machine). DiscrTree.Basic/Types/Main add another +0.46 G on the same run (13.60 G without them) | none | elaborator core (the four entries stay `# pending` until this is under 2%), Meta optimization pass |
| `environment_find_q` reads `map₁` through generated accessors and `HashMapExt`: call slean-env's native `find?` | measured on core/Simp: 2.3 G self vs 0.56 G for slean-env's `find_q` with the same lookups | none | elaborator core, Meta optimization pass |
| `whnfCore`, `isDefEqQuick` and `inferType` match on full generated views (`Expr::view` 2.7 G on core/Simp): tag tests and single-field accessors on the hot paths | measured: `whnf_core_go` closure 2.5 G, `Expr::view` 2.7 G self on core/Simp | none | elaborator core, Meta optimization pass |
| grind: `GoalM` state updates in slean-grind (`setENode`, the to-process queue, the congruence table, parents, split bookkeeping) clone `Goal.toGoalState` and the updated field inside `state().update`, so each update copies the goal state's fields and path-copies the persistent map instead of updating it in place | claimed: by construction (the clone keeps the old object alive across the `with_*`); not measured | none | kernel, grind optimization pass (take the field out with `make_mut().take`, as `with_*` sets it) |
| grind AC: `getNext?` finds the queue's minimum (`Std.TreeSet.min?`) by folding the whole tree, because lean-containers' `tree_map::raw` has no `min` | claimed: O(n) per step instead of O(log n); not measured | none | kernel, with a `min_entry` in lean-containers |

## Compiler (LCNF, IR)

All of these keep the compiler's output byte-identical (spec 001 FR3, `cargo xtask compiler-diff`). Source: [mizchi/lean4#1] §4, instructions compiling `Lean.Elab.App`.

| Opportunity | Evidence | Owner, when |
|---|---|---|
| Load the IR an `init!` step interprets lazily: decode a module's declarations on first lookup instead of `FileEnv::open_modules` decoding the whole import closure (spec 016 FR22). | measured: at 80124081 one interpreted startup constant cost every `lean` process 1.9 s and 1.1 GB, nearly all `open_modules` and `Decoder::name` (perf) | IR, when a startup step interprets again |
| `simp` tracks used variables in a hash set instead of a tree set | claimed: ~3% of the total | IR, compiler optimization pass |
| `ToImpure.collectUseInfo` updates its sets and maps in place | claimed: ~2% of the total | IR |
| `inlineProjInst?` internalizes only the part of an instance a projection needs | claimed: 1.82G → 973M | IR |
| `FunDeclInfoMap.update` with a pure lookup | claimed: 1.01G → 487M | IR |
| Cache imported declarations (and misses) in `getDecl?`; look up imported LCNF declarations by name | claimed: 494M → 243M; ~0.7% | IR |
| Constructor tracking in `simp` without copies (`getIndInfo?`, `simpCtorDiscr?`) | claimed: 352M → 271M, 439M → 359M | IR |
| `isRuntimeBuiltinType` with a hash set; specialization keys with `Core.transform` | claimed: 61M → 8M; ~0.5% | IR |

## Native code generation (AOT and JIT only)

These change the generated IR and C, which must stay byte-identical to Lean's (spec 001 FR3). They can live only in slean's own AOT/JIT backend, which compiles IR to machine code without writing it out, checked by the AOT variant of the Mathlib comparison.

| Opportunity | Evidence | Owner, when |
|---|---|---|
| Pass loop state field by field (`flattenStructParams`) | claimed: 34% of the 4.9× on byte kernels ([mizchi/lean4#1] §1.1, §7) | IR, after the port |
| Loop counters and array indices in machine words; one bounds check for neighboring accesses | claimed: up to 25× on xxh64 with the passes above ([mizchi/lean4#1] §1.2–1.4) | IR, after the port |
| Return small structures, `Option`/`Except` and `EST.Out` results unboxed | claimed: lean-zstd 1.45×, stage-2 compiler 4–8% fewer instructions ([mizchi/lean4#1] §2) | IR, after the port |
| Borrowed `Task.get`; don't share freshly allocated empty arrays in CSE | claimed ([mizchi/lean4#1] §2.4) | IR |
| JIT on by default | waiting on its Mathlib run being identical (spec 015 DEC-1) | oracle, then IR |
| AOT library must not slow the edit loop: a touched file costs 17.4 s with AOT vs 7.7 s without | measured on Mathlib | build, in progress |
| Load the AOT library without eager relocation (lazy binding, a prelinked or mmap'd image): every process pays ~0.35 G instructions to load it | measured: mathlib/startup 13.32 G with AOT vs 12.97 G with SLEAN_AOT=0 at 15967573 (wall 4.77 s vs 5.89 s: AOT still wins overall) | build |

## Fast kernel (paused, spec 002 DEC-9)

| Opportunity | Evidence | Constraint |
|---|---|---|
| Inductive blocks through the reference port | measured: 9% of Mathlib export cycles (32.6 s → 29.5 s when skipped); a first NbE check of the block's types gave only −0.5% instructions / −2% cycles on typeclass, and its regression test did not catch an injected bug (a discriminating case needs a parameter domain that mentions a block constructor) | checking constructor types needs an environment with only the block's types visible |
| Compact term table (16–17-byte columns instead of 32-byte nodes) | measured: nodes are 3.4 GB on Mathlib; term reads in the evaluator's slow path are ~9% of its cycles; gruszka's IPC is 1.55 vs our 1.25 | none |
| Export reader: intern names off the main thread | measured: the records stage (names, 1.75 s) is one of three ~2 s stages of the Mathlib export read; deferring declarations alone gave nothing | none |
| Lazy arguments, designed in from the start | measured: never-compared arguments are 9–15% of evaluation misses; a bolt-on prototype rejected valid exports and was slower | none |
| Keep facts about constants across sessions | measured: session resets redo work (+4% instructions after the memory-footprint change) | `-j` independence (spec 014 FR4) |
| Current gap | Mathlib export 31.0 s; gruszka 28.7 s; nano-lean 42.9 s | |

## Imports, builds and the architecture

| Opportunity | Evidence | Constraint |
|---|---|---|
| Lazy declaration loading through an on-disk name index; one packed archive per package instead of ~55k .olean parts | measured: 55k file opens per `import Mathlib` | FR3 for the files Lake writes |
| Native `lake build` for workspaces with Lake-only custom targets (ProofWidgets) | measured: a Mathlib no-op takes ~1 s natively vs 11 s through Lake | Lake's verdict wins when a Lake-only target is stale (spec 031) |
| Declaration-level reuse after an edit | measured: 134 of 275 commands reused on an Order/Basic proof edit (ideal: 274) | soundness (spec 030) |
| Build server holding Mathlib and the caches across files (`slean serve`) | design in INCREMENTAL.md | none |
| Never find the same proof twice: a proof cache across builds keyed by the statement and the facts the search read | design (Dec 7 analysis) | needs step-counted limits instead of allocation-counted heartbeats |
| Compile Mathlib's knowledge: instances into a resolver, simp sets into matching code, `decide` into compiled kernel evaluation | design (Dec 7 analysis) | same answers in the same order (FR7) |
| Interned ids and arenas for `Expr`, `Level` and `Name` instead of reference-counted heap objects | design (Dec 7 analysis): RC and freeing are 18–25% of hot profiles | only once all Lean code (Mathlib's included) runs through slean's own code generation; ported code reaches data only through generated views, so the change lands in the generator, not in ported code |
| Memoize `slean_record::keyed::ext_fp` per extension while a build records (an extension's name never changes) | measured: hashing the extension name was 338 samples (1.06%) of core/simp in plain mode before slean-env computed it only behind `active()`; while recording, every keyed read still hashes it | none (the same fingerprints) |

## Idiomatic Rust (after the port)

Ported code mirrors Lean's code and data so compiled Lean can keep calling it (spec 002 FR1, FR2). Once Lean's compiled implementation leaves the binary, these make it ordinary Rust. Counts are from a scan of the ported crates on Dec 9.

| Opportunity | Evidence | Constraint | Owner, when |
|---|---|---|---|
| Borrow instead of clone: ported functions take Lean objects by value, as Lean's calling convention does, so callers clone (each clone is a reference-count increment). Take `&Expr`/`&Name` where the callee only reads | `.clone()` per 1,000 lines: slean-grind 136, slean-compiler 94, slean-elab 90, slean-meta 85, slean-simp 81, slean-sym 78, slean-tactic 73 | functions compiled Lean calls keep Lean's ownership until it is gone; Rust-only helpers can switch now | each owner, after the port |
| Rust names: `_q` (Lean's `?`), `_bang` (`!`) and `_prime` (`'`) suffixes become Rust conventions (`find_*` returning `Option`, panicking accessors, descriptive names) | about 1,150 such functions (slean-meta 192, slean-grind 192, slean-data 176, slean-sym 161, slean-lake 147) | spec 002 FR1 mirrors Lean's names while modules are ported and checked against Lean | each owner, after the port |
| Rust data instead of Lean's: linked `List` becomes `Vec` or slices, big-number `Nat` for small counters and de Bruijn indices becomes `u32`/`usize`, `LBool` becomes `Option<bool>` | `List<` 830 uses (slean-tactic 294); `Nat` constructions about 1,400 (slean-sym 286, e.g. `Nat::small(0)` for bound variables) | data compiled Lean reads keeps Lean's layout (FR2) | each owner, after the port |
| Typed values instead of untyped `Obj` in generic containers | slean-data 1,261 `Obj` mentions (`zip_masked(&LArray<Obj>, …)`) | generics over Lean objects need the views' kinds | olean/db, after the port |
| Scope guards instead of continuation closures: `with_local_decl(…, \|m\| …)` and the other `with*` combinators become RAII guards that restore state on drop, so code reads top to bottom and recursion uses fewer stack frames | about 1,100 `\|m\|` closures (slean-tactic 271, slean-meta 234, slean-pp 228); the Rust path uses ~30% more stack per elaboration level than Lean's (spec 023 FR6) | the guard must restore exactly what Lean's combinator restores, exceptions included | elaborator core (lean-types handles), after the port |
| Rust errors instead of Lean exceptions, and no shape panics: `.expect("an Option")` on object shapes becomes typed views; `Exception` objects become Rust error enums | slean-lake 264 `unwrap`/`expect`, slean-tactic 87, slean-data 84 | Lean code catches these exceptions by id while it exists | each owner, after the port |
| Direct calls instead of `lean_calls` imports once both sides are Rust | about 5,600 `lean_calls`/`lc::` call sites (slean-elab 1,052, slean-meta 859, slean-grind 741) | the dispatch slots (spec 016 FR26) already route these to Rust at run time | IR (generator), after the port |
| A lazy `trace!` macro instead of `if is_tracing_enabled { trace(\|_\| m!(a.clone(), …)) }` | the pattern repeats the enabled check and clones its arguments in every traced function | trace output must stay identical | elaborator core, any time |

[mizchi/lean4#1]: https://github.com/mizchi/lean4/pull/1
