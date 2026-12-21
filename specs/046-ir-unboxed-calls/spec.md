**ID**: `046-ir-unboxed-calls` · **Created**: 2026-12-20 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-jit · **Builds on**: spec 015, spec 017

# Unboxed calls in compiled code: internal entries, multi-value returns, flattened structures, known closures

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's IR passes every value that is not a scalar as a `lean_object *`. A function returning a pair, an `Option`, an `Except` or an `EStateM.Result` allocates a constructor that its caller takes apart and frees; a loop whose mutable state is a few `UInt64`s (an `MProd` chain, the shape every `for`/`while` in a `do` block compiles to) allocates the chain's constructors and a box per `UInt64` on every iteration; a closure passed to a function that is not specialized is called through `lean_apply_*`. Lean's C backend keeps all of this: clang cannot see through a heap object it does not own.

slean-ir compiles whole units (an executable's or a library's modules, a JIT batch) and can see the producer and the consumer of each such object. This spec makes the code it compiles pass and return those objects' fields in registers: every function whose IR allows it gets an internal entry with an unboxed signature, which the unit's callers use, and its usual C symbol becomes a wrapper kept for everything outside the unit (exports, closures, the interpreter, other toolchains). Nothing changes for Lean code, its results, its output or its heartbeats; only the machine code is faster.

The work is split with three other tracks (DEC-4): IR owns Cranelift lowering (spec 015), multi-version owns RC elimination, cross-module inlining and heap layouts, perf-meta owns typed LCNF. This spec owns the calling convention and the IR-to-IR passes that choose it.

## Terms

- **Unit**: the declarations compiled together into one object or one JIT batch: an executable's modules (spec 017 DEC-10), a library's module (spec 015 FR13), a JIT batch (spec 015 FR10).
- **Standard entry**: a function's C symbol with Lean's C ABI (objects as `lean_object *`, scalars unboxed, owned and borrowed parameters as the IR marks them), as Lean's C backend emits it.
- **Shape**: a tree describing a value the code never needs as a heap object: a constructor of a type with one constructor (`Prod`, `MProd`, `PProd`, a `structure`) whose fields are shapes or leaves, or a type with several (`Option`, `Except`, `EStateM.Result`) as a tag plus, for each field slot, the union of the constructors' fields there. A **leaf** is one machine value: an object, or a scalar of an IR scalar type; an object leaf whose every definition is a `box` of a scalar of type `T` and whose every use is an `unbox` (or another such leaf) is a scalar leaf of type `T`.
- **Plan**: for one function, the shape of each parameter and of the result (a shape of one leaf is no change).
- **Internal entry** (`f._unboxed`): the function with its plan's signature: each shaped parameter as its leaves, the result as its leaves (Cranelift multi-value return).
- **Wrapper**: the standard entry of a function with a plan: it takes its parameters apart, calls the internal entry and builds the result object.
- **Virtual object**: a constructor value of a known shape that compiled code keeps as its leaves and never allocates.

## Requirements

- **FR1 — Internal entries and wrappers.** For every function of a unit whose plan is not the identity, compiled code MUST define the internal entry, and the function's standard entry MUST be its wrapper. A call from the unit to such a function MUST call the internal entry. Everything else keeps the standard entry: `@[export]` and `@[extern]` symbols, closure objects and partial applications (their code pointer is the standard or `_boxed` entry), the interpreter's native lookup (spec 015 FR16), module initializers, and units that do not know the plan.
- **FR2 — A plan depends on the declaration alone.** A function's plan MUST be computed from its own IR declaration and constructor information, deterministically, so that a unit compiling a call to another unit's function computes the same plan from the IR that unit's `.slean` holds (cross-module calls read the callee's IR, spec 017). The internal entry's symbol MUST carry a digest of its plan, so a caller built from another plan fails to link or to resolve its lazy slot (spec 015 FR13) instead of running with a wrong signature.
- **FR3 — Multi-value returns.** A function whose every `ret` returns a constructor of one shape, a virtual object of it, or the result of a call returning it (a tail call, including the self tail calls of loops) MUST return that shape's leaves in registers: no constructor allocated, no reference counting of it. Sums return their tag as one more leaf. A call from the unit whose result the caller only takes apart (`case`, `proj`, `isShared`, `dec`, `del`), or returns from an internal entry of the same shape, MUST bind the leaves; a constant whose value is a constructor of the shape, returned, is taken apart there (its fields shared, its object released). The first step covers constructors without scalar fields, in executables (FR6), on hosts where FR10's convention holds.
- **FR4 — Flattened parameters.** A parameter used only by projections, `case`, `isShared` and the reset/reuse pattern of one shape MUST be passed as that shape's leaves; nested shapes flatten recursively; scalar leaves MUST be passed unboxed. An owned shaped parameter's leaves are owned by the internal entry; a borrowed one's are borrowed.
- **FR5 — Virtual objects inside a function.** A constructor of a known shape that does not escape its function (it reaches only projections, `case`, join point parameters, `ret` under FR3, internal-entry arguments under FR4, and the explicit RC of λRC on it) MUST NOT be allocated. Its reference counting MUST be resolved where the code is compiled: a virtual object is exclusive (`isShared` is false, `reset` reuses it, a `dec` that frees it releases its object leaves), so the code's own `inc`s and `dec`s of its fields keep their meaning. An object that escapes (stored in a heap object, passed to a function without a plan or to the interpreter, captured by a closure) MUST be built where it escapes.
- **FR6 — Heartbeats.** Code that runs in the elaborator (JIT batches, libraries) MUST still charge each removed allocation's heartbeat where spec 015 FR2 requires it; an executable's object charges none (spec 017 DEC-10).
- **FR7 — Known closures.** A call of a closure whose function is known where the code is compiled (a partial application of a known declaration, possibly through join points or a known instance's field) MUST be a direct call of that declaration with the closure's fixed arguments and the call's arguments. A higher-order function of the unit called with a known closure argument MAY be specialized on it: a copy of the callee in which that parameter is the known closure, keyed by the closure's declaration and its fixed arguments' shapes. In an executable, a call passing a closure capturing nothing (`pap h`, or a closed term that is one) MUST call such a copy of its callee when the callee only applies that parameter saturated, counts it, passes it on to a function or closes a closure over it that can be copied so in turn (their copies made together, a closure over it becoming one capturing nothing), and each copied body, of this unit or another module, names no closed term of another module and nothing unknown: in the copies the applications are direct calls of `h`, or, when `h`'s body is a few straight-line instructions (Lean's `_boxed` wrapper: unbox, call, release, box), that body inlined. A closure capturing nothing (`pap f` with no argument) of a function the unit calls directly MUST be one persistent object of the unit (`m_rc` 0: never counted, never freed), the function's address relocated into it, rather than an allocation at each run; outside an executable its allocation's heartbeat is charged (FR6).
- **FR8 — Same behavior.** With every requirement above applied, compiled code MUST produce the results, output and errors interpreter mode produces (spec 015 FR1), and no more heartbeats than Lean charges (spec 015 FR2).
- **FR9 — Measured.** *(review)* Each step's commit MUST carry same-box before/after numbers: callgrind instructions and `perf stat` cycles and wall of lean-bench's `native-runtime` and of the unboxed-calls micro-suite (one executable per pattern: `MProd` loop state, scalar structure arguments and results, a known closure through `foldl`, `Option`, `Except`, `StateM` and `IO` results), against the previous step and stock Lean.
- **FR10 — Calls in tail position are jumps.** Where Cranelift's `tail` calling convention passes register arguments, returns one value and preserves registers exactly as the platform's C convention does (x86-64 System V), a compiled Lean function whose arguments all fit in registers MUST take it, and a function's last instruction `let x := f ys; ret x` MUST be a jump (`return_call`) when `f` is such a function called directly, or a closure the call saturates whose code takes at most six arguments (its fixed arguments and `ys`, released as `lean_apply_<n>` releases them; through one helper of the unit per argument count, which dispatches on the closure, so that each site is a jump); not from a function holding stack constructors, nor where heartbeats are charged after the call. A chain of such calls, mutual recursion and chains of continuations included, MUST run in constant stack, as Lean's C does under a C compiler.
- **FR11 — Scalar constants.** A read of a constant (a declaration without parameters, such as a closed term) whose value is a small scalar built from literals (small `Nat` literals and `Int.ofNat` of them up to `INT_MAX`, whose box is the `Nat` literal's) MUST be that literal where it is read, in every mode: no once cell, cell address or initializer address is needed there.
- **FR12 — Case dispatch.** Alternatives of a `case` that are the same code up to the names of the variables and join points they bind, and know the same of the discriminant, MUST be compiled once, sharing one block (C compilers' tail merging of identical cases), unless the alternatives learn something apart (a comparison's outcome, spec 015 FR46's versions). A dispatch whose tags fall in at most four runs of consecutive tags with one target each (unnamed tags going to the default) MUST be a chain of range checks, not a jump table.
- **FR13 — Counting constants.** In an executable, an `inc` or `dec` of a variable bound to a read of one of the unit's constants (persistent: ground objects laid out with `m_rc` 0, computed ones marked by `lean_obj_once_cold`, `[init]` ones by the module initializer) MUST NOT be compiled, as Lean's C backend emits none for a constant's variable (`unless persistent`); it is decided on the bodies as compiled, by what binds each variable there.
- **FR14 — Scalar or object first.** A `case` on an object MUST test whether the object is a scalar before anything else (a constructor without fields is `lean_box(cidx)`, one with fields an object whose tag is `cidx`), then dispatch on the scalar's value or on the object's tag among that kind's alternatives only (FR12), the constructors no alternative names going to the default. Without a default (every constructor named), a kind with one alternative MUST read nothing more (no tag load for a list's `cons`) and a kind no alternative has MUST NOT be tested for; with one, a kind no alternative names goes to the default without reading anything; and a kind the discriminant's type excludes (an `obj` is never a scalar, a `tagged` value always one) MUST NOT be tested for. The tag a case dispatches on MUST be 32 bits wide, so that a jump table's dispatch needs no check that it fits the table's index. Lean's C backend computes `lean_obj_tag` (a branch, a shift or a load, then a merge) and dispatches on it.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: internal entries and wrappers named in the unit's symbols; a closure of a planned function calls its standard entry` | review |
| FR2 | `review: plans computed by one function of the declaration; digests in symbols` | review |
| FR3 | slean-ir `plans_take_fresh_constructors_and_tail_calls`, `a_result_is_taken_apart_or_escapes`, `results_returned_in_registers_run_as_the_c_built_ones`; `review: micro-suite results equal to stock's, allocation counts lower` | unit, integration, review |
| FR4 | `review: micro-suite results equal to stock's, allocation counts lower` | review |
| FR5 | `review: λRC patterns (reset/reuse, isShared, projected fields' inc/dec) kept exact` | review |
| FR6 | `review: heartbeat counts of JIT code equal before and after` | review |
| FR7 | slean-ir `closures_capturing_nothing_are_static_and_run_as_the_c_built_ones`, `a_known_closure_specializes_its_callee_and_runs_as_the_c_built_one`; `review: micro-suite foldl` | integration, review |
| FR8 | `oracle lean-tests`; `review: interpreter and compiled results compared on the micro-suite` | integration, review |
| FR9 | `review: numbers in each commit message` | review |
| FR10 | `slean-ir tail_conv_is_system_v_for_register_arguments`, `mutual_tail_calls_run_in_constant_stack`, `closure_tail_calls_run_in_constant_stack` | unit, integration |
| FR11 | slean-ir `scalar_constants_are_read_as_literals_and_run_as_the_c_built_ones` | integration |
| FR12 | slean-ir `bodies_differing_in_their_bound_names_only_are_the_same_code`, `tags_going_to_one_block_are_one_run`, `matches_with_arms_of_the_same_code_run_as_the_c_built_ones` | unit, integration |
| FR13 | slean-ir `only_the_counting_of_constants_is_dropped`, `constants_shared_without_counting_run_as_the_c_built_ones` | unit, integration |
| FR14 | slean-ir `cases_test_for_a_scalar_before_a_tag_and_run_as_the_c_built_ones` | integration |

## Decision log

### DEC-1 — Unboxed values are Lean IR's own `struct` and `union` types

The internal entries' bodies stay Lean IR: a multi-value result is a variable of type `IrType::Struct` (Lean's `IRType.struct`, which Lean's compiler of v4.36.0 never produces), built by `ctor` with that type, read by `proj`, returned by `ret`, bound by a call of an internal entry; a sum is `IrType::Union`. The interpreter never sees them: only the passes of this spec make them, after the unit's declarations are read, and only the Cranelift translation reads them. No new IR instruction or expression. Considered: a separate IR for compiled code (a second translator to maintain), new `Expr` variants (every `match` of the interpreter changes for code it never runs). Dec 20, 2026.

### DEC-2 — The passes work on λRC

slean-ir only has the IR the `.slean` stores, after Lean's reset/reuse, boxing and RC passes; it cannot run them again. The passes resolve the explicit reference counting of virtual objects where they compile (FR5) instead of removing it and inferring it anew. Dec 20, 2026.

### DEC-3 — Wrappers keep every outside caller working

The standard entry exists for every function and behaves as before, so closures, exports, the interpreter, other modules compiled without plans and older libraries keep calling what they call today. Only calls a unit compiles knowing the plan use internal entries. Dec 20, 2026.

### DEC-4 — The split with IR, multi-version and perf-meta

- IR (spec 015): Cranelift lowering of every IR operation, instruction selection, inlined runtime fast paths, how objects and libraries are linked. This spec adds only the lowering of `struct`/`union` values, multi-value signatures and the calls and returns of internal entries.
- multi-version: cross-module inlining (`opt/cross_inline.rs`), heap layouts (`opt/flat_layout.rs`), RC elimination (`opt/rc_opt.rs`); cloning keyed on unique ownership and constants. The order is `opt::cross_inline`, then this spec's passes (`conv/`), then `opt::flat_layout`, then `opt::rc_opt`. One shared helper clones a declaration (`opt/`).
- perf-meta: typed LCNF. Once its types reach slean-ir, plans read field types from them instead of inferring scalar leaves from `box`/`unbox`.
Agreed by message, Dec 20, 2026.

### DEC-5 — Tail calls through the `tail` convention itself, not wrappers

FR10 compiles the eligible functions themselves in Cranelift's `tail` convention instead of giving them `tail` internal entries behind System V wrappers: `return_call` is only legal from a `tail` function, and a wrapper would add a call to every outside entry (each closure call from the runtime, each interpreter call of native code). On x86-64 System V the two conventions coincide for register arguments and one result, which `tail_conv_is_system_v_for_register_arguments` holds, so outside callers and callees (C, Rust, closures of any origin) need no wrapper. AArch64's `tail` passes arguments from `x2` (it reserves `x0` and `x1`), so there functions keep AAPCS64 and calls stay calls until FR1's wrappers exist. Considered: wrappers everywhere (a call more per outside entry), trampolines (not C's semantics). Dec 20, 2026.

## Open questions

- **OQ1 — JIT batches.** A batch compiled earlier is called through its entry slot (spec 015 FR12). Do later batches call its internal entries (a second slot per function), or only the functions of their own batch?
- **OQ2 — Union slots.** A sum's constructors may hold fields of different types in the same position; is a slot per (position, type) cheaper than a slot per position with a bit cast?
