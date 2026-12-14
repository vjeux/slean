**ID**: `019-compiler` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: IR · **Builds on**: spec 001, spec 002, spec 016

# The compiler: exact output

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in all capitals, as shown here.

## Intent

slean-compiler ports Lean's code generator (`Lean/Compiler/LCNF`, `Lean/Compiler/IR`, `Lean/Compiler/*.lean`) line for line, module by module, whole pass groups per batch. What it produces must be what Lean produces, byte for byte: the IR and C it emits and the compiler data it stores into `.olean` files. LCNF's declarations escape to Lean (PhaseExt saves them, user passes may run between ported ones), so they stay Lean objects; only the passes' internal state is plain Rust.

## Terms

- **LCNF objects**: `Decl`, `Code`, `LetDecl`, `FunDecl`, `Param`, `Alt`, `Arg`, `LetValue` and the other values of `Lean/Compiler/LCNF/Basic.lean`, read and built through lean-types' generated views.
- **Pass-internal state**: data a pass builds and drops itself (Simp's state, the analyses of JoinPoints and ElimDeadBranches, Specialize's caches), never stored nor passed to Lean code.
- **Batch**: a group of whole modules ported together, switched off until its landing gate (spec 004 FR3).

## Requirements

- **FR1 — Exact output.** For every module of Lean's own build, the `.ir` and `.c` files and the compiler data in `.olean` files (PhaseExt's LCNF declarations, the IR extension) MUST be byte-identical to Lean's, with ports on (spec 001 FR3). A batch's landing gate compiles a sample of Lean's own modules and the regression inputs in `crates/slean-compiler/tests/diff` with both compilers and compares every file they write (`cargo xtask compiler-diff`).
- **FR2 — LCNF objects as views, sharing preserved.** Ported functions MUST read and build LCNF objects through lean-types views, and MUST keep Lean's sharing: where Lean returns an argument unchanged (`update…!`'s pointer-equality checks, `if ptrEq …`, `Array.mapM` on an empty array), the port returns the same object, so the object graphs that reach `.olean` files are the same. A literal constructor object that Lean's compiled code holds as a static closed term and that can reach saved data (a binder name's prefix such as `_x`) MUST be one object per site in the port too, shared by every call (`closed!`): `.olean` files share constructor objects by address, only strings and scalar arrays by contents.
- **FR3 — Pass-internal state in Rust.** A pass's internal state MAY be plain Rust; it MUST NOT be stored where Lean code reads it, and what the pass computes from it MUST equal Lean's (iteration orders included: hash maps keyed as Lean's are iterated in Lean's order where the order is observable).
- **FR4 — Swapped like any port.** Each ported declaration MUST be an `export!` entry (spec 016), so that `SLEAN_RUST` switches it off and `SLEAN_RUST_CHECK` compares it call by call with Lean's original; a batch's entries land in `ports.txt` only once its gate passes.
- **FR5 — Scope sets cost what Lean's persistent sets cost.** A pass's (or the LCNF checker's) set of variables in scope MUST NOT be copied per binder: Lean's sets are persistent (an insert shares the rest), so a copy per `let` makes a chain of N bindings quadratic in time and memory, with every enclosing binder's copy alive at once. Such a set is extended in place and restored through an undo trail. A Lean map a pass updates MUST be unshared before the update (its structure's fields taken out first, as Lean's compiled code resets the structure), or every update copies it.
- **FR6 — The local context in Rust during a run.** While a `CompilerM.run` that Rust starts is active, `CompilerM.State.lctx` MAY be held in Rust (`lctx_store`): its six maps MUST then be exact mirrors of the `Std.HashMap`s the same inserts and erases build (bucket count, each bucket's cells in order, size), so that the `LCtx` built from them wherever it is read as a Lean value (a message's context, the pretty printer) is the one Lean would hold. Lean code that reads or writes the state itself (a pass an installer added; `modifyLCtx` is `@[inline]`) MUST run with the real `LCtx` in the state, and what it leaves there MUST be taken back; any other read of the state's field during such a run MUST fail loudly. A run Lean code starts (the `CompilerM.run` export) keeps its local context in the state.
- **FR7 — The LLVM bindings as Lean's release builds them.** Lean's releases build without LLVM, so each `@[extern]` declaration of `Lean.Compiler.IR.LLVMBindings` but `llvmInitializeTargetInfo` (a no-op) MUST fail as it does there: `lean_always_assert`'s report at its line of `src/library/llvm.cpp` (the release build's path), then `unreachable_reached` ends it as there: on the thread of Lean's shell (`lean --run`, `lean --bc`) the shell's `catch` prints its message and the process exits with 1; anywhere else (a task, such as an `#eval`; a compiled program) libc++ reports it uncaught and the process aborts (`SIGABRT`). They MUST be slean-compiler-ir's natives (`llvm_natives`, through `ports.txt`), so that Rust callers (slean-server's `EmitLLVM`) call them directly and a binary without libLean links them.

## Verification plan

| Req | Test | Kind |
|---|---|---|
| FR1 | `xtask compiler-diff` (control: `ReduceArityHygiene.lean` differs on a build whose `_redArg` name skips `Name.append`'s macro scopes; `LambdaLiftingNameReset.lean` on a build whose lambda-lifting counter does not restart); `oracle slean-tests` (tests/lean/compiler/specialize_traces.lean: the specializer's traces; simp_big_nat_cases.lean: a `casesOn` of a `Nat` literal of 2^64 or more binds the literal minus one; big_nat_literals.lean: such literals through folding, literal discriminants and the interpreter, by value) | integration |
| FR2 | `xtask compiler-diff` (sharing shows in `.olean` bytes); slean-compiler-ir `var_jp_maps_collect_every_binding` (mkVarJPMaps's maps, join point bodies and case alternatives included); `oracle lean-tests` with the batch's modules in `--rust-check` while porting | integration |
| FR3 | `xtask compiler-diff`; slean-tests `tests/lean/compiler/simp_inline_info_traces.lean` (FunDeclInfoMap.format, in `Std.HashMap.toList` order) | integration |
| FR4 | `oracle lean-tests` with each batch's modules in `--rust-check` | integration |
| FR5 | slean-tests `tests/lean/compiler/generated_data_heavy.lean` (a 4,000-entry list literal: 11.8 s and 4.8 GB before, 4.1 s and 0.5 GB after, the reference 3.9 s and 0.7 GB), `tests/lean/compiler/join_point_chain.lean` (600 join points under a growing scope, output as the reference's); lean-bench `core/generated-data-heavy` | integration |
| FR6 | slean-compiler `mirror_map_builds_leans_map` (a mirror and the Lean map after 5000 inserts and erases over 300 keys, across the expansions; control: an `expand` that moves each bucket from its tail fails it); slean-tests `tests/lean/compiler/lctx_store_user_pass.lean` (a pass the file installs reads the state's `lctx` mid-pipeline and finds every binder; a parameter another one makes before `saveBase` is there after it); `xtask compiler-diff` | unit, integration |
| FR7 | slean-compiler-ir `a_binding_aborts_as_leans_release_does` and `a_binding_in_leans_shell_exits_as_leans_release_does` (each reruns its test binary as a child that calls `createContext`: stderr byte for byte and `SIGABRT` or exit code 1, as v4.36.0's release binary on `#eval Lean.LLVM.createContext` or a compiled program, and on `lean --run` or `lean --bc`); `xtask direct-calls --check` (slean-server's `EmitLLVM` and `llvm_bindings` call the natives, not lean-calls) | unit, integration |

## Decision log

### DEC-1 — LCNF objects stay Lean objects

PORT-DESIGN.md makes data that never escapes to Lean code plain Rust. LCNF declarations escape: PhaseExt saves them into `.olean` files, whose writer keeps the object graph's sharing by pointer, and passes registered by users run between ported ones. A Rust representation with a codec at the boundaries would rebuild objects and change the sharing (`.olean` bytes) unless the encoder tracked every node's origin, and would convert at every pass while the port is partial. So LCNF objects stay Lean objects behind views (FR2), and only pass-internal state is Rust (FR3). 2026-12-08.
