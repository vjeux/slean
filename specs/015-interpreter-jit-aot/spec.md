**ID**: `015-interpreter-jit-aot` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: IR · **Builds on**: spec 001

# The IR interpreter, JIT and AOT

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean-ir runs compiled Lean IR in place of Lean's C++ interpreter (`ir_interpreter.cpp`): `#eval`, `[init]` declarations, macros and elaborators defined in the file being elaborated, Lake's lakefiles. A JIT (Cranelift) and ahead-of-time libraries can run the same IR as native code. Users see the interpreter only through results and error messages, so those must be Lean's. The JIT and AOT are speed options and must never change what a program prints.

## Terms

- **Interpreter mode**: the default; slean-ir interprets IR bodies and calls native code for compiled declarations.
- **JIT**: `SLEAN_JIT=1`; hot declarations are compiled with Cranelift (FR12: `SLEAN_JIT_THRESHOLD` runs, default 1024).
- **AOT library**: a shared library of compiled modules built by slean-build, loaded by default (`SLEAN_AOT=0` turns it off).

## Requirements

- **FR1 — Lean's results and errors.** In every mode, evaluation MUST produce the results, output and error messages that Lean's C++ interpreter produces, including its messages for missing native implementations (`Could not find native implementation of external declaration '<name>'`).
- **FR2 — Heartbeats.** On a reference-stable command, evaluation MUST NOT charge more heartbeats than Lean does (spec 001 FR5); charging fewer is allowed. The JIT and AOT charge statically.
- **FR3 — JIT is opt-in.** The JIT MUST run only when `SLEAN_JIT=1`. With it on, every result MUST be what interpreter mode gives (FR1). It becomes the default only once its Mathlib run is identical and not slower than without it (DEC-1).
- **FR4 — AOT is on by default.** AOT libraries MUST be built and loaded unless `SLEAN_AOT=0`, and with `SLEAN_AOT=0` they MUST NOT be loaded. Every result MUST be what interpreter mode gives (FR1).
- **FR5 — JIT constants by reference.** A constant the JIT loads from the interpreter's environment MUST be taken as a new reference and marked multi-threaded, never marked persistent: marking an object persistent while another thread holds it deadlocks.
- **FR6 — Extern constants without a C entry.** A call of a nullary extern declaration that has no C entry for the native backend (an `[init]` or `meta` declaration) MUST go through the interpreter's constant evaluation, as interpreter mode does.
- **FR7 — AOT updates never block a build.** Without `--aot`, `slean build` MUST return once its modules are built and leave the AOT library update to a background process; an update superseded by a newer build MUST stop before replacing anything, updates MUST run one at a time, and the library and its manifests MUST be replaced by renames, so that a process loading them sees a consistent library. A module changed since the library was built keeps it from being loaded where that module is imported, and such a process runs in the interpreter (FR1). An update relinks only an overlay of the objects that changed since the base library was linked, and relinks the base (whose identity import images key on) only when it is missing, was built by another compiler, or the overlay would hold more than a tenth of the objects (at least 64). `--aot` builds the libraries in the foreground.
- **FR8 — Overlay libraries.** A package's AOT library MAY have an overlay: `library.overlay`, in `library`'s format, naming a small library of the modules relinked since the base. An imported module MUST use the overlay's object when its IR hash is the overlay's entry, else the base's; each library MUST be loaded only when one of its own members is imported and every imported member is current, the overlay before the base so that its symbols interpose.
- **FR9 — One interpreter per environment and thread.** A top-level evaluation (no interpreter active on the thread) on the environment the thread's previous top-level evaluation ran on (the same environment and options objects, `is_eqp` in C++) MUST reuse that evaluation's interpreter, its decoded code and constant cache included; on another environment it MUST get a new interpreter, and the reused one is dropped. While it waits, the reused interpreter MUST hold references to its environment's objects, so they stay alive and no other environment can take their identity. Results stay FR1's: Lean's C++ interpreter makes one interpreter per top-level evaluation, so an import that runs each module's interpreted `[init]` declarations decoded and evaluated their IR again at every call.
- **FR10 — The JIT compiles hot code only.** A JIT batch MUST compile only the function that reached the threshold and, transitively, the functions it calls that the interpreter has run; a function the interpreter never ran stays out of the batch. Compiled code MUST call such a function through the interpreter until the function is compiled in turn, and its native code from then on. Compiling MUST NOT wait for the environment: a batch looks up only the functions the interpreter resolved (and their boxed wrappers), a declaration of the module being elaborated only once that module's kernel-checked environment has finished (until then the function's runs count again from zero), and compiled code calls a function whose declaration it did not get through the interpreter.
- **FR11 — Compilation cost.** Release builds MUST compile without Cranelift's IR verifier, which checks code without changing it (debug builds, and so the tests, and `SLEAN_CRANELIFT_VERIFY=1` run it). The JIT MUST compile without Cranelift's optimizations, whose cost a process pays again for every function it compiles; object code (AOT libraries, compiled once) keeps them. JIT batches above 64 IR instructions (`SLEAN_JIT_RC_INLINE_MAX`) MUST count references through calls of shared helpers, compiled once per process, rather than inline, which gives Cranelift several times the instructions to compile; smaller batches (the hot loops and recursions of `#eval` programs) count inline, as object code does (`SLEAN_JIT_RC=inline` or `helpers` decides for every batch).
- **FR12 — What counts as hot.** A function MUST be compiled once it ran `SLEAN_JIT_THRESHOLD` times (default 1024) in the interpreter, a run being an interpreted call or an iteration of its loop (a self tail call); a constant (no parameters) runs once per interpreter and is never compiled. Once a function is compiled, the interpreter MUST run its native code wherever it would run its body: a call through a stub closure or a slot resolved before the compilation, and the rest of a loop under way (a self tail call returns the native call's result).
- **FR13 — AOT libraries load without looking up their own symbols.** Object code MUST reach the functions, variables and module initializers of packages' other modules (the declarations an AOT library defines: `lp_` symbols, and their modules' initializers) through lazy slots of its own, resolved at their first use in the process's global scope (so an overlay's definitions come first, FR8), and a library MUST bind each object's references to those definitions of its own when it is linked. Every other symbol keeps its relocations and stays preemptible: Lean's own declarations (bound to the process, or failing the load when the process lacks one, as before), Lake's modules (slean's `lake` also defines them, and its definitions keep interposing) and `@[export]` names. Loading a library then looks up only those symbols.
- **FR14 — Compiled code is shared by threads.** A function compiled just in time runs on every thread that calls it, so what its code keeps for later calls (the environment and options it was compiled under, the constants it loaded) MUST be multi-threaded objects (atomic reference counts), as values given to a task are: two threads updating a single-threaded count at once lose updates and free the object early.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests` | integration |
| FR2 | `oracle heartbeats` | integration |
| FR3 | slean-ir `interp::jit_switch_tests::jit_is_off_unless_slean_jit_is_one`; `oracle lean-tests` with `SLEAN_JIT=1`; `oracle mathlib-modules --strict` with `SLEAN_JIT=1` (Dec 9, main b060912a: 8,713/8,713, 0 regressions against the default, 2,719 s against 1,636 s) | unit, integration, corpus |
| FR4 | slean-build `aot::tests::aot_is_on_unless_slean_aot_is_zero`; `oracle lean-tests`; `oracle mathlib-modules` | unit, integration, corpus |
| FR5 | TODO: a unit test in which two threads use a JIT-loaded constant while another loads it | unit |
| FR6 | `oracle lean-tests` (tests/pkg/user_attr, with `SLEAN_JIT=1 SLEAN_JIT_THRESHOLD=1`) | integration |
| FR7 | slean-build `aot::tests::newer_generations_supersede_older_updates` and `aot::tests::edits_go_to_the_overlay_and_the_base_stays`; the touched-file and no-op `slean build` times on Mathlib, AOT on and off (commit of record) | unit, benchmark |
| FR8 | slean-ir `jit::aot::tests::overlay_members_interpose_on_the_base` | unit |
| FR9 | slean-ir `interp::reuse_tests::top_level_calls_on_one_environment_share_an_interpreter`; `oracle lean-tests`; `oracle mathlib-modules --canary` | unit, integration, corpus |
| FR10 | slean-ir `jit_compiles_hot_code_only`; `jit_pile_hot` and `compile_pile_hot` (every function compiled at its first interpreted call, before its callees ran); `oracle lean-tests` with `SLEAN_JIT=1 SLEAN_JIT_THRESHOLD=1`; Mathlib.Algebra.Order.Monoid.Canonical.Basic with `SLEAN_JIT=1 SLEAN_JIT_THRESHOLD=1` (waited forever on its own kernel-checked environment before, Dec 12) | integration, corpus |
| FR11 | slean-ir `jit::settings_tests::verifier_only_when_asked_and_jit_code_unoptimized`; `compile_pile_hot_rc_helpers` and `compile_pile_hot_rc_inline` (every function compiled at its first run, each way of counting references); instructions with `SLEAN_JIT=1` before and after (commit of record) | unit, benchmark |
| FR12 | slean-ir `jit_compiles_hot_loops`; `jit_pile_hot` and `compile_pile_hot` (stub closures and loops switch to native code at their first run); Mathlib canary CPU with `SLEAN_JIT=1` against without (commit of record) | integration, corpus |
| FR13 | slean-ir `aot_libraries_bind_lazily_and_interpose` (no dynamic relocation names a symbol of the library; a base module calls an overlay's edited function); no-image `import Mathlib` instructions with Mathlib's library loaded (commit of record) | integration, benchmark |
| FR14 | Mathlib.Algebra.Order.Monoid.Canonical.Basic with `SLEAN_JIT=1`, ten processes at a time, 120 runs (Dec 12: 6 aborted on a freed environment before, none after); `oracle mathlib-modules` with `SLEAN_JIT=1` | corpus |

## Decision log

### DEC-1 — AOT on by default, the JIT opt-in

AOT libraries are on by default: vjeux, Dec 9: "Yes make it the default", after the AOT variant matched the default on all 8,713 Mathlib modules with 0 regressions, at 12% less CPU than the reference, and passed lean-bench item by item (spec 001 FR8). The JIT stays opt-in (`SLEAN_JIT=1`) until its Mathlib run is identical and not slower than without it, the bar ported code meets (more than 2% slower gets fixed or switched off). Its Dec 9 run (main b060912a, `--strict`) was identical, 8,713/8,713 with every one of the JIT log's 1,584,785 lines a success, but took 2,719 s against 1,636 s without it (+66%); it was the default for one commit (bf2a3783) and was switched back. Interpreter mode stays available (`SLEAN_AOT=0`) and is checked nightly. Dec 9, 2026.

### DEC-2 — Unsafe stays only where machine code is involved

Under SAFETY.md, the interpreter and the C API move onto lean-obj's safe API and tier-2 glue. Only the JIT/AOT code paths and one tier-1 primitive (calling a native symbol with a signature known at run time) keep `unsafe`. 2026-12-08.
