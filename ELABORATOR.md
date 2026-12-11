# Elaborator core (slean-meta)

Status: **E0, design** (elaborator-core track). Shared with the frontend, kernel, runtime, build, olean/db, IR and oracle tracks for comments.

Most of the time of a Lean build goes to elaboration: in a 38,409-file build, type class resolution was 19.5% and tactics 11.5%; in a proof-heavy project about 65% went to tactics, `simp`, type classes and unification. slean-meta replaces the hot paths of Lean's elaborator (`Lean.Meta`: `whnf`, `isDefEq`, `inferType`, `instantiateMVars`, type class resolution, discrimination trees, `simp`'s rewriting) with Rust, behind Lean's own API, in two modes:
- **exact** (the default): same results, messages, declarations **and heartbeats** as Lean v4.36.0;
- **fast** (opt-in): algorithmic improvements, measured by the oracle, promoted to the default only once their results are identical on Lean's tests, lean-bench, grh-compact and Mathlib.

## 1. Where elaboration time goes in Lean v4.36.0

### Method

`cargo xtask elab-prof run` elaborates files with `lean -Dprofiler=true` under `perf record` with call graphs, and `cargo xtask elab-prof report` aggregates the runs: Lean's own profiler categories, and from the samples the time per Lean function (self and inclusive), per elaborator component, and per runtime "leaf class" (where the CPU is when sampled). The `lean` binary is Lean v4.36.0 built from the tag with clang and frame pointers (`cargo xtask lean-build --cmake-arg '-DLEAN_EXTRA_CXX_FLAGS=-fno-omit-frame-pointer -mno-omit-leaf-frame-pointer' --cmake-arg '-DLEANC_EXTRA_CC_FLAGS=...'`): the release build has no frame pointers, and `perf --call-graph dwarf` loses most samples on it. Symbols are demangled with a port of `Name.demangle`.

A **component** is a set of Lean functions recognized by name (`whnf` is `Lean.Meta.whnf*`, `unfoldDefinition?`, `reduceMatcher?`, `deltaBetaDefinition`, ...; the table is `BUCKETS` in `xtask/src/elab_prof.rs`). *Exclusive* time of a component is the time of the samples whose innermost component frame belongs to it, including the runtime functions it calls (allocation, reference counting, hash maps); *inclusive* time counts every sample with a frame of the component anywhere on the stack.

Caveat: the kernel's `perf_event_max_stack` is 127 on the measurement machine and could not be raised (system profilers hold perf events), and 49% to 87% of the samples are deeper than that. Exclusive and leaf-level numbers only need the innermost frames and are exact; inclusive numbers of outer functions (`isDefEq`, `synthInstance`, tactics) are **lower bounds**.

Corpora (one 40-core AMD EPYC Genoa machine, Mathlib tag `v4.36.0` = `fc4f59e`, its options from `lakefile.lean`, each file run from the package root so module names match `lake build`):
- **Mathlib**: all 8,689 Mathlib modules under Lean's profiler only (no perf): 6.0 CPU-hours (2.5 s per module on average), 12 minutes on 32 parallel jobs, no failure.
- **Mathlib-400**: 400 Mathlib modules sampled uniformly (`--sample 400 --seed 1`), 3.1e12 cycles. Uniform sampling makes the cycle shares an unbiased estimate of a whole Mathlib build (minus writing `.olean` files).
- **lean-bench Mathlib**: lean-bench's `mathlib-v4.36.0-module` programs `typeclass-grh` (grh-compact's `StickelbergerInteger.lean`), `aesop` and `tactics`, 2.6e11 cycles, two thirds of it `typeclass-grh`.
- **lean-bench core**: 12 of lean-bench's 14 core programs (all single files), 5.5e11 cycles.
- grh-compact as modules on v4.36.0 is being ported by the oracle track and will be added when it lands.

### Lean's profiler (share of the time in categories)

| category | Mathlib | Mathlib-400 | lean-bench Mathlib | lean-bench core |
|---|--:|--:|--:|--:|
| import | 14.2% | 17.5% | 14.1% | 2.0% |
| interpretation (library tactics, linters) | 16.4% | 16.9% | 3.3% | 15.2% |
| blocked (waiting for parallel tasks) | 10.1% | 15.7% | — | 1.8% |
| typeclass inference | 16.4% | 14.0% | 36.6% | 4.2% |
| elaboration | 8.8% | 6.7% | 1.4% | 16.7% |
| tactic execution | 7.7% | 6.6% | 16.7% | 15.7% |
| simp | 7.6% | 5.8% | 7.6% | 8.9% |
| type checking (kernel) | 6.2% | 5.6% | 2.5% | 17.6% |
| aesop | 0.6% | 0.6% | 9.4% | — |
| linting (with Mathlib's header and declaration-type linters) | 4.6% | 4.0% | 0.2% | 0.8% |

Lean's categories are exclusive (a category's time excludes nested categories, `time_task.cpp`) and measured in wall-clock time; the Mathlib run oversubscribed the machine (32 jobs of several threads each), which inflates all categories alike. Over all of Mathlib, type class inference, interpretation and importing are each a sixth of the time; elaboration, tactics, `simp` and the kernel together a third.

### perf: components (share of all cycles)

| component | Mathlib-400 excl. | incl. | lean-bench Mathlib excl. | incl. | core excl. | incl. |
|---|--:|--:|--:|--:|--:|--:|
| whnf | 11.1% | 12.5% | 12.9% | 14.9% | 8.3% | 9.8% |
| isDefEq | 3.4% | ≥25.5% | 3.8% | ≥59.8% | 3.4% | ≥15.5% |
| inferType | 4.1% | 8.5% | 5.4% | 11.8% | 2.5% | 6.3% |
| synthInstance | 2.9% | ≥18.5% | 13.3% | ≥39.5% | 1.1% | ≥5.5% |
| instantiateMVars | 2.5% | 2.5% | 5.1% | 5.1% | 1.5% | 1.5% |
| DiscrTree | 2.5% | 3.6% | 5.4% | 6.2% | 1.0% | 1.9% |
| simp | 1.6% | ≥13.2% | 2.0% | ≥13.4% | 1.5% | ≥9.9% |
| other elaboration (`Lean.Elab.*`, `Lean.Meta.*`) | 17.8% | | 26.4% | | 23.4% | |
| import, .olean | 13.1% | 19.8% | 4.6% | 7.3% | 0.9% | 1.3% |
| interpreter | 12.6% | 19.4% | 9.5% | 18.7% | 9.9% | 13.2% |
| kernel (C++ type checker) | 8.7% | 8.7% | 3.3% | 3.3% | 21.1% | 21.1% |
| operating system, or no component on the stack | 12.5% | | 6.1% | | 9.7% | |

Entry points, inclusive (Mathlib-400 / lean-bench Mathlib / core): `lean_is_expr_def_eq` 24.9 / 59.3 / 14.7%, `SynthInstance.main` 14.1 / 35.8 / 2.7%, `lean_simp` 9.8 / 10.6 / 8.9%, `lean_whnf` 8.3 / 10.5 / 5.7%, `lean_infer_type` 4.6 / 10.0 / 4.1%, `lean_instantiate_expr_mvars` 1.9 / 4.3 / 1.1%, `lean_replace_expr` 3.7 / 3.8 / 1.2%.

### perf: where the CPU is (leaf class, share of all cycles)

| leaf class | Mathlib-400 | lean-bench Mathlib | core |
|---|--:|--:|--:|
| reference counting and freeing (`lean_dec_ref_cold`, `lean_del_core`, `mi_free`, ...) | 16.4% | 20.4% | 22.2% |
| allocation (`lean_alloc_small_object_core`, `mi_malloc`, array copies) | 8.6% | 10.7% | 8.3% |
| hash maps, tries, local and metavariable contexts | 6.9% | 7.5% | 6.1% |
| `Expr` operations (replace, instantiate, abstract, loose bvars) | 5.5% | 8.0% | 8.8% |
| hashing, equality of names and expressions | 4.8% | 3.8% | 4.1% |
| environment and extension lookups | 2.3% | 1.9% | 1.7% |
| tasks, `ST.Ref`, mutexes | 2.7% | 2.3% | 1.4% |

Inside the elaborator components (exclusive time of whnf, isDefEq, inferType, synthInstance, instantiateMVars, DiscrTree, simp and other elaboration), **memory management is a third of the cycles** on Mathlib-400 (rc/free + alloc: 16.3% of 45.9%), and 56% of isDefEq's own frames. `lean_dec_ref_cold` alone is 8.5% (self) of all Mathlib-400 cycles.

### Hot spots

- **`deltaBetaDefinition`** (unfolding a definition in `whnfCore`/`unfoldDefinition?`): 4.0% of Mathlib-400. Half is `instantiateValueLevelParams` (a one-entry-per-name cache, then `Expr.instantiateLevelParams`), half `Expr.betaRev` (C++ `instantiate`).
- **`Expr.instantiateLevelParams`** itself, from all callers (type inference of constants through `instantiateTypeLevelParams`, unfolding): 3.8% of Mathlib-400 and of lean-bench Mathlib. It is `Expr.replace` (C++ `lean_replace_expr`, a `std::unordered_map` cache) calling a Lean closure for every visited node, which allocates an `Option` and walks universe levels; 98% of `lean_replace_expr`'s time comes from it. Lean master made it native after v4.36.0 (lean4#15928) and caches default unfoldings (lean4#16155).
- **Type class candidates** (`SynthInstance.getInstances`): for every candidate instance the discrimination tree returns, Lean creates fresh universe metavariables (`mkFreshLevelMVar` = `mkFreshId` + `MetavarContext.addLevelMVarDecl`), whether or not the candidate is ever tried: 15% of `typeclass-grh` (`mkFreshLevelMVar` alone 10.8%), 2.4% of Mathlib-400. Lean master instantiates them lazily (lean4#16132).
- **State copies**: `mkFreshId` updates `Core.State` through its `ST.Ref`; when a saved state (backtracking in `isDefEq`, `synthInstance`, `observing`) still references it, the 10-field structure is copied (one allocation, nine increments, later nine decrements) on every fresh name. `mkFreshId` is 5.0% of `typeclass-grh` (3.7% self).
- **Freeing search state**: 7.2% of `typeclass-grh` is `lean_dec_ref_cold` directly under `SynthInstance.main`, freeing the search's tables and metavariable contexts when a query ends.
- **Discrimination trees**: `getUnify` (instances), `getMatchWithExtra` (simp) and `getMatch`: 2.3% of Mathlib-400, 5.2% of lean-bench Mathlib; building trees (`insertAux`, `Key.lt`, simp sets assembled per `simp [...]` call) another 1%.
- **Constant lookups**: `getUnfoldableConst?` is 2.6% of Mathlib-400, 40% of it in `Environment.findAsync?` / `AsyncConstantInfo.toConstantInfo` (v4.36.0's asynchronous environment, also for imported constants).
- **The C++ `replace`**: `lean::replace_rec_fn` is 6.6% inclusive of Mathlib-400 with `std::unordered_map` nodes and `std::function` callbacks (lean4 master has a flat cache in `replace_fn.h`). It is the frontend track's port.
- Outside this track: importing (17.5%: `finalizeImport`, `mark_persistent`), the interpreter (17%: Mathlib's tactics and linters), the kernel. These belong to the olean/db, IR and kernel tracks.

## 2. What "exact" means for a replacement

### Heartbeats

In Lean v4.36.0 a heartbeat is one **small-object allocation**: `lean_alloc_small_object` (constructor objects of any size, scalar boxes such as `UInt64`, thunks, tasks and promises, external objects, the header object of a big number) increments a thread-local counter. Arrays, strings and closures (`lean_alloc_object`) do not. `lean_expr_eqv`/`lean_expr_equal` add one heartbeat per visited pair of non-leaf nodes (`expr_eq_fn.cpp`).

The counter is observed at:
- `Core.checkMaxHeartbeats` through `checkSystem` in `whnf`, `isDefEq`, `simp`'s steps, `Meta.transform`, `hasAssignableMVar`, `synthesizeSyntheticMVars`, ...;
- type class resolution's own budget (`synthInstance.maxHeartbeats`, from `withCurrHeartbeats` at `SynthInstance.main`, checked at every `step`): a sub-budget, so the count decides which instances are found;
- user code: `IO.getNumHeartbeats` (Aesop's per-rule limits, Mathlib's `count_heartbeats`, `#count_heartbeats`).

So a replacement must leave the counter equal to Lean's at every observation point inside it, and at its return. Between two observation points only the total matters, not where it is charged.

### Reference counts are observable

Lean's compiled code updates objects in place when they are not shared (`reset`/`reuse`, `lean_is_exclusive`), and allocates (a heartbeat) when they are. So the reference count of an object at such a point decides an allocation, and is observable through heartbeats. Examples on hot paths: the `NameGenerator` and `Core.State` in `mkFreshId`, `Meta.State` in every cache insertion, the nodes of the `PersistentHashMap`s of caches and metavariable contexts, the `Core.Context` copied by `withIncRecDepth`. Two consequences for exact mode:
- **Reference parity:** when control returns to Lean or C++ code (a return, or a call into a function slean-meta does not replace), every object that code can reach has the reference count it would have in Lean's own execution. A Rust replacement keeps no reference that Lean's code would not keep (no Rust-side cache holding Lean objects across calls in exact mode), and passes arguments to Lean callees with the same sharing as Lean's code (an argument Lean's code still uses after the call is shared during it).
- **Reuse parity:** where Lean's code reuses or copies an object, the replacement charges a heartbeat exactly when Lean's code would allocate.

Pointer identity (`ptrEq`, `PtrMap`, the C++ caches keyed by address) only affects speed in Lean's code, except through the work it saves, which can change heartbeats; the replacement keeps Lean's caching decisions.

### Order and everything else

Candidates come in Lean's order (instances, simp lemmas, unification hints): reversing ties breaks most files (ARCHITECTURE.md). Fresh names and metavariable ids come from the same `NameGenerator` in the same order (they appear in messages, `?m.123`). Messages, traces and info trees are produced by the same Lean code or byte-identical Rust.

## 3. Design

### 3.1 Seams

Lean's own forward declarations are the natural seams: `Meta/Basic.lean` declares `@[extern "lean_whnf"] opaque whnf`, and `WHNF.lean` implements it with `@[export lean_whnf] whnfImp`; every caller of `whnf`, compiled or interpreted, goes through the C symbol. The same pairs exist for `lean_infer_type`, `lean_is_expr_def_eq`, `lean_is_level_def_eq`, `lean_synth_pending`, `lean_checked_assign`, `lean_simp` and `lean_dsimp`; `lean_instantiate_expr_mvars`, `lean_instantiate_level_mvars` and the `Expr` operations are C++ externs. (An `@[export]` without a forward declaration, such as `lean_assign_mvar`, is not a seam: Lean's callers call the export directly.)

- A C++ extern is replaced by defining its symbol in Rust: `cargo xtask slean` renames the C++ definition to `slean_cpp_<symbol>` (kept for cross-checks).
- A forward-declared Lean export is replaced by a patch in `lean-patches/` that renames the export (`@[export lean_whnf]` becomes `@[export slean_lean_whnf]`): callers of `whnf` reach slean-meta's `lean_whnf`, and the Lean original stays callable (its own recursive calls stay in Lean).
- A Lean function without an export keeps its name and IR signature; the patch makes its body call an extern (`@[extern "slean_meta_..."]`). `@[specialize]`/`@[inline]` functions are replaced at their (few) specialization sites instead. `cargo xtask lean-patches-check` verifies that no IR signature changes, so Mathlib's compiled code and the interpreter keep working.
- slean-meta's files in `lean-patches/` are numbered from `0050-meta-*.patch` on; the read-recording hooks of the build track are separate files (`0001-slean-hooks.patch`).
- Each replaced symbol is behind a switch, so slean runs with any subset of replacements, and with none (the baseline). `SLEAN_META=off|exact|check|fast` selects the mode at run time; per-function overrides (`SLEAN_META_OFF=whnf,...`) bisect a difference.

### 3.2 Data: Lean objects, read in place

In exact mode slean-meta works on Lean's own objects (`lean_object*` for `Expr`, `Level`, `Name`, `LocalContext`, `MetavarContext`, `Environment`, the monad states): no conversion, no copy. Typed views over them:
- `ExprRef<'a>`: a borrowed `Expr` (no reference count traffic) with the cached `Expr.Data` (hash, `approxDepth`, `hasFVar`, `hasExprMVar`, `hasLevelMVar`, `hasLevelParam`, `looseBVarRange`), the constructor tag and fields; `Expr`: an owned reference (increments and decrements explicit, as in Lean's IR).
- Constructors allocate through the runtime's `lean_alloc_ctor` with Lean's layout and `Expr.Data` computation (`lean_expr_mk_data`), so they count heartbeats like Lean's.
- The monad: a MetaM function in v4.36.0's C is `f(args..., Meta.Context, ST.Ref Meta.State, Core.Context, ST.Ref Core.State)` returning an `EStateM` result (constructor 0 with the value, constructor 1 with the `Exception`); the world token is erased. slean-meta's `MetaCx` carries the four pointers; reads borrow the state (`lean_st_ref_get`), writes take it, update it with Lean's reuse rule and put it back.

The persistent structures Lean code reads (metavariable assignments, caches, the environment) stay Lean structures in exact mode: Rust operations on `PersistentHashMap`, `PersistentArray`, `NameMap` and `LocalContext` are ports that allocate exactly the nodes Lean's operations allocate.

### 3.3 Charged heartbeats

Rule: **a replacement follows the λRC IR of the function it replaces, not its source.** For each allocation site of the IR (`ctor`, a failed `reuse`, a scalar box) the replacement either allocates the same object (when the object survives: a result, a cache entry, a new metavariable declaration) or **charges** one heartbeat without allocating (when it would be dead before any observation point: `EStateM` results between Rust functions, `Option`s and pairs consumed at once, copies of contexts such as `withIncRecDepth`'s `Core.Context`). Closures and arrays cost no heartbeat and are free to disappear. Freeing is never counted, so Rust may defer or batch it.

Where the IR checks `lean_is_exclusive`, the replacement charges exactly when Lean's object would be shared: from the real reference count when the replacement holds the same references as Lean's code at that point, adjusted by the references Lean's code would hold (known statically from the IR) otherwise.

Tooling:
- `slean-ir dump` of Lean's `.ir` lists every allocation and reuse site of a function; a port starts from that listing.
- Cross-check mode (3.5) compares heartbeat deltas call by call against Lean's original; any difference is a bug with a reproducing call.
- Charges go through one function (`charge(n)`, the runtime's thread-local counter).

This is where exact mode's speed comes from, without changing any count: no allocation, initialization and freeing of short-lived objects, no `EStateM` result objects between Rust functions, no closures or `lean_apply_N` dispatch, borrowed instead of counted references, flat Rust code instead of monad-transformer code, and faster ports of the data structures with identical node allocation.

### 3.4 One algorithm, two backends

Each replacement is written once, generic over a backend:
- the **exact backend** works on Lean objects and charges heartbeats at the IR's sites; it mirrors Lean's control flow step by step, including the order of every observation point;
- the **fast backend** uses Rust-native state for whole operations: a metavariable assignment table with an undo trail (a checkpoint is a trail position, not a copy of persistent maps), interned or hashed expressions, flat caches. It materializes the net effect into Lean's objects only at **sync points**: when the operation returns to Lean code, or calls Lean code that can read the state (unification hints, simprocs, user extensions, `implemented_by` code, tactics). Inside one `synthInstance` query or one `isDefEq` problem, most intermediate assignments are rolled back and never reach Lean's persistent structures.

Fast-mode algorithmic changes (section 5) are switches on top of the fast backend.

### 3.5 Cross-check mode

`SLEAN_META=check` runs, for every replaced call, Lean's original and the replacement on the same inputs, with the frontend's primitives (`crates/slean-leanobj`, `crosscheck.rs`):
1. snapshot the `Meta.State` and `Core.State` refs (and the heartbeat counter);
2. run the original (`slean_lean_whnf`, or `slean_cpp_<symbol>`): result or exception, final states, heartbeat delta;
3. restore, run the replacement;
4. compare results by structural graph serialization (`object_call`), the final states field by field against the snapshot (`object_call_diff`, cost proportional to the changes), heartbeat deltas exactly, and the sharing of the result (exclusive or not);
5. continue with the original's state and result, so a difference does not propagate.

Inside the original's run, nested calls of replaced functions (which go through the same C symbols) are sent to the originals too (a thread-local flag), so one level is checked at a time; `SLEAN_META_CHECK=whnf,...` restricts checking to some functions.

### 3.6 Caches and the incremental build

- Caches inside one command (Lean's `Meta.Cache`) stay Lean's in exact mode.
- In fast mode, caches keyed by pointer or by in-process ids affect speed only and live as long as the objects they key; they are dropped at the end of a command.
- A cache that outlives a command (fast mode's cross-declaration whnf, inferType and defeq caches for closed terms; the type class cache) is keyed by content fingerprints (BLAKE3-128 over a canonical serialization, never pointers or ids) and records every lookup, hit or miss, as a `TcCache` read through `slean_build::record`; a command's delta includes the entries it added (INCREMENTAL.md §3, §7, decision 2).
- Constant reads go through the choke points of INCREMENTAL.md §3: type inference reads a constant's interface (`findConstVal?`), unfolding its body.

### 3.7 Indexes from slean-db

Imported instances and simp lemmas are discrimination tries in slean-db (`InstanceIndex`, `db.simp()`), verified identical to Lean's trees on `import Mathlib` (olean/db track, c52db9a, 4188f41). slean-meta implements `getMatch`, `getUnify` and `getMatchWithExtra` over them plus the environment's local additions, in Lean's order: children in `DiscrTree.Key.lt` order (whose constant cases use `Name.quickLt`), root iteration in `PersistentHashMap` fold order (including `alter`'s move-to-end in collision nodes), values with `insertVal`'s rule. In exact mode the result must be the array Lean's `DiscrTree` would return, element for element, and the allocations of Lean's traversal are charged. This also removes the cost of building those trees at import time once the frontend imports through slean-db.

## 4. Replacements, in order

Shares are of all cycles (Mathlib-400 / lean-bench Mathlib). Expected speedups of exact-mode ports come from removing memory-management and dispatch overhead (a third of the elaborator's cycles, section 1) with the algorithm unchanged; they are estimates until measured.

### E1 (exact mode, cross-checked)

| # | replacement | seam | share | expected |
|---|---|---|--:|---|
| 1 | `Expr.instantiateLevelParams` and its callers (`instantiateValueLevelParams`, `instantiateTypeLevelParams`, `ConstantInfo.instantiate*LevelParams`) | patch bodies → extern | 3.8 / 3.8% | 3–5x on it: no closure call and no `Option` per node, a flat cache; result nodes identical |
| 2 | `DiscrTree.getUnify`, `getMatch`, `getMatchWithExtra` over Lean's tries (then slean-db's) | patch bodies → extern | 2.3 / 5.2% | 2x; later removes tree building at import |
| 3 | `SynthInstance.getInstances` (candidate filtering and fresh universe levels) | patch body | 2.4 / 15% | 1.5x in exact mode (the allocations stay); fast mode removes most of it (section 5) |
| 4 | `whnf` core: `whnfEasyCases`, `whnfCore`, `unfoldDefinition?`, `getUnfoldableConst?`, `deltaBetaDefinition`, `reduceMatcher?`, projections, `whnfImp`'s cache | `lean_whnf` | 8.3 / 10.5% | 1.5x |
| 5 | `instantiateMVars`: the frontend's faithful port of the C++ (`lean_instantiate_expr_mvars`), moved into slean-meta | C++ symbol | 1.9 / 4.3% | as the frontend measures; fast mode next |

Measured on lean-bench's Mathlib programs and grh-compact files, before/after, same machine, with `cargo xtask elab-prof` and lean-bench's runner.

### E2

| # | replacement | seam | share |
|---|---|---|--:|
| 6 | `inferType` (with `isProofQuick`, `isPropQuick`, `getLevel`, `inferAppType`, `throwFunctionExpected` paths) | `lean_infer_type` | 4.6 / 10.0% incl. |
| 7 | `isDefEq` core: quick checks, `isDefEqArgs`, lazy delta reduction, eta and proof irrelevance, `checkAssignment`, `processPostponed`, level defeq | `lean_is_expr_def_eq`, `lean_is_level_def_eq`, `lean_checked_assign` | ≥24.9 / ≥59.3% incl. |
| 8 | type class resolution: `SynthInstance.main` (tabled resolution: generators, consumers, answers, resume), table keys, the cache | `lean_synth_pending`, `synthInstance?` | ≥14.1 / ≥35.8% incl. |
| 9 | `simp`'s rewriting: `Simp.rewrite?`, `tryTheorem`, congruence, the simp-lemma tries | `lean_simp`, `lean_dsimp` | 9.8 / 10.6% incl. |
| 10 | metavariable-context operations (assign, lookup, `mkFreshExprMVar`, `mkFreshLevelMVar`, `mkFreshId`, `withNewMCtxDepth`, `saveState`/`restore`) | patches | spread out |

E2 also brings the fast backend and the first fast-mode wins (section 5), measured by the oracle.

Expected total, exact mode: the replaced region is roughly half of Mathlib's CPU time (the rest is importing, interpretation, the kernel, parsing and the OS, owned by other tracks); 1.5x on that region is about 15% of a Mathlib build. The large wins are fast mode's.

## 5. Fast-mode candidates

Each is a switch, measured by the oracle (outputs, verdicts, heartbeat differences) on Lean's tests, lean-bench, grh-compact and Mathlib, and promoted only once identical everywhere. Prior art from Lean master after v4.36.0 is named where it exists (it will also be in v4.37.0, which slean will target once released).

| candidate | where it saves | prior art |
|---|---|---|
| fresh universe metavariables of instance candidates created lazily, only for tried candidates | ~10% of type-class-heavy files | lean4#16132 |
| unfoldings cached across calls (`instantiateValueLevelParams` keyed by level list, default unfoldings of applications) | most of `deltaBetaDefinition`'s 4% | lean4#15928, #16155 |
| Rust-native metavariable context with an undo trail (checkpoints and rollbacks in O(1), no `Core.State`/`Meta.State` copies) | backtracking in `isDefEq` and type class search; the freeing of search state | |
| stuck problems wake only when a metavariable they wait on is assigned (postponed type class problems retried at every step today) | grh's `StickelbergerInteger`: 292,000 repeated queries on v4.35.0 | |
| sharing-aware traversals everywhere (`instantiateMVars`, `collectDeps`, smart unfolding, `Core.transform`, linters) | removes the exponential walks found so far | lean4#17021, #16707, #16225 |
| caches across declarations for closed terms (whnf, inferType, defeq), content-keyed, recorded reads | repeated work across a file | |
| constant lookups for imported constants without the asynchronous-environment path | 40% of `getUnfoldableConst?` | lean4#16673 |
| bulk freeing of a query's objects (arena per `synthInstance` query) | 7% of `typeclass-grh` | runtime track |
| type class resolution compiled per library version (ARCHITECTURE.md, "compiled knowledge") | instance matching | |

## 6. Verification and measurement

- Exact mode: cross-check mode on Lean's test suite, lean-bench and grh-compact files (call by call: results, states, heartbeat deltas); then the oracle without cross-checking (messages, declarations, `.olean` files) on Lean's tests, lean-bench, grh-compact and Mathlib at milestones.
- Fast mode: the oracle with `--slean-env SLEAN_META=fast` against a default-mode baseline (`--baseline`), reporting every item that changes.
- Speed: before/after numbers from the same machine in each commit message: `cargo xtask elab-prof` on the corpora above, lean-bench's runner (interleaved runs), and the oracle's instruction counts.

## 7. Interfaces with other tracks

- **Frontend:** the patch pipeline (`lean-build --patches`, `xtask slean`), the C++ ports (`replace`, `instantiate`, `abstract`, `Expr` equality and hashing; `instantiateMVars` moves to slean-meta), the cross-check primitives (`slean-leanobj`).
- **Runtime:** heartbeats identical to Lean's runtime (`lean_alloc_small_object` and `expr_eq_fn`'s counter), a C entry point to add n heartbeats at once, and possibly scoped bulk freeing. Reference counting and freeing are 16–22% of all cycles: the single largest leaf cost.
- **Build:** recorded reads for caches that outlive a command (section 3.6).
- **olean/db:** instance and simp tries per environment, exact order (section 3.7).
- **Kernel:** `isDefEq`'s calls into the kernel (`Kernel.isDefEq`, `Kernel.whnf` from `decide` and `rfl`), K3's exceptions and heartbeats.
- **IR:** allocation-site listings of Lean's IR for ports; library tactics run natively call into slean-meta's symbols like compiled Lean code does.
- **Oracle:** `--slean-env`, `--baseline` for fast-mode comparisons, the grh-compact corpus.

## 8. Milestones

- **E0:** this document; `cargo xtask elab-prof`.
- **E1:** slean-meta with the exact backend, the cross-check harness for MetaM functions, replacements 1–5, cross-checked on Lean's tests and lean-bench; speedups measured on lean-bench's Mathlib programs and grh files.
- **E2:** replacements 6–10, the fast backend, the first fast-mode wins measured by the oracle.
