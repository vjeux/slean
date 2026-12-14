# Chapter 7 — Compilation and execution

*Lean's code generator and interpreter, and slean's interpreter, JIT compiler and native libraries*

This chapter covers the stage that turns definitions into code that runs. Its input is a definition the elaborator has accepted (Chapters 4 and 5). Its outputs are compiled forms saved with the module (Chapter 8), C files for `lean -c`, and, whenever elaboration needs it, the result of running the code.

The kernel of Chapter 6 does not rely on this stage to check a proof, so a compiler bug produces a wrong program, not a false theorem. Two conditions bound that statement: a tactic such as `native_decide` admits compiled results into a proof through an axiom (Chapter 5), and the checker trusts the runtime and any plugins of the process it runs in.

## Code that runs while Lean checks a file

A proof assistant runs a great deal of code while it checks proofs. Four kinds of code run during elaboration:

1. `#eval` commands, which compile a term and run it;
2. macros, elaborators and tactics, written in Lean and called by the elaborator;
3. `[init]` declarations, which run when a module that declares them is imported;
4. Lake's `lakefile.lean`, which is elaborated and run to configure a build.

Lean's own modules, `Init`, `Std`, `Lean` and `Lake`, are compiled into the toolchain's executables and shared libraries, so their functions run as native code. Everything else runs in Lean's IR interpreter unless a native library provides it. A tactic defined in Mathlib, which Lean does not compile to native code, is interpreted every time a proof uses it.

This chapter follows one definition through every stage:

```lean
-- Lean source
namespace Demo

def map (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: map f as

end Demo
```

Lean's own `List.map` would make a poor example: its compiled code is never generated from this definition. The theorem `List.map_eq_mapTR`, tagged `@[csimp]`, tells the compiler to use the tail-recursive `List.mapTR` instead. `Demo.map` keeps the textbook definition all the way down.

## LCNF: base, mono and impure phases

Lean v4.36.0 compiles through *LCNF*, Lean Compiler Normal Form: an A-normal form in which every intermediate value has a name, and control flow is explicit through `cases`, join points and `return`. The compiler runs a fixed list of passes over a group of declarations, in three phases.

> **Figure 7.1 — The LCNF pass list of Lean v4.36.0** *(static)*
>
> - **Concept:** compilation is one ordered list of passes in three phases, saving each phase's result.
> - **Content:** four columns of pass names, top to bottom. Base, 18 entries: `init`, `pullInstances`, `cse`, `simp`, `floatLetIn`, `findJoinPoints`, `pullFunDecls`, `reduceJpArity`, `simp`, `eagerLambdaLifting`, `checkTemplateVisibility`, `specialize`, `findJoinPoints`, `simp`, `cse`, `saveBase`, `inferVisibility`, `toMono`. Mono, 10 entries, ending in `lambdaLifting`. Mono after lambda lifting, 8 entries, ending in `extractClosed`, `toImpure`. Impure, 14 entries, from `pushProj` to `saveImpure`. The three `save` passes are drawn in slate.
> - **Caption:** Fifty pass entries take a definition from elaborated terms to impure code.
> - **By hand:** 18 + 10 + 8 + 14 = 50 entries.

The *base* phase works on code that still has types and proofs. Its passes simplify and inline, find join points, lift local functions, and *specialize* functions such as `map` on the arguments they are called with. `@[implemented_by]` swaps a definition for its implementation here, before specialization:

```
-- Compiled IR: Lean 4 (stock) output, trace.Compiler.saveBase for Demo.map
def Demo.map α β f x.1 : List β :=
  cases x.1 : List β
  | List.nil =>
    let _x.2 := @List.nil _;
    return _x.2
  | List.cons head.3 tail.4 =>
    let _x.5 := f head.3;
    let _x.6 := @map _ _ f tail.4;
    let _x.7 := @List.cons _ _x.5 _x.6;
    return _x.7
```

The *mono* phase erases what code cannot observe. Types and proofs become `◾`, polymorphic values the type `lcAny`, and `reduceArity` moves the work into `Demo.map._redArg`, which no longer takes the two type arguments:

```
-- Compiled IR: Lean 4 (stock) output, trace.Compiler.saveMono for Demo.map._redArg
def Demo.map._redArg f x.1 : List lcAny :=
  cases x.1 : List lcAny
  | List.nil =>
    let _x.2 := [] ◾;
    return _x.2
  | List.cons head.3 tail.4 =>
    let _x.5 := f head.3;
    let _x.6 := Demo.map._redArg f tail.4;
    let _x.7 := List.cons ◾ _x.5 _x.6;
    return _x.7
```

`Demo.map` itself becomes a one-line wrapper that calls `_redArg`. The *impure* phase then makes memory explicit, as the next section shows.

The pass list is extensible. A declaration of type `PassInstaller` tagged `@[cpass]` inserts or replaces passes, for the modules that import it. Each phase's result is saved in the module's data, so a later module can specialize or inline an imported function from its saved LCNF.

## Reference counts, boxing and reuse

Chapter 1 described Lean's memory model: objects carry reference counts, and an object referenced exactly once, an *exclusive* object, may be updated in place. In Lean v4.36.0 the passes that implement this model are LCNF passes of the impure phase, run in this order:

1. `insertResetReuse` pairs a constructor match with a constructor of the same size built later, so the matched cell can be reused.
2. `inferBorrow` marks parameters that a function only reads as *borrowed*, written `@&`: the caller keeps the reference.
3. `explicitBoxing` inserts boxing and unboxing of scalars, and creates the `_boxed` variants of functions with scalar parameters.
4. `explicitRc` inserts every `inc` and `dec`.
5. `expandResetReuse` turns each reset-reuse pair into an explicit test of exclusivity.
6. `coalesceRC` merges the increments of one variable within a basic block into a single `inc`, and its decrements into a single `dec`.

Here is the cons branch of `Demo.map._redArg` after these passes:

```
-- Compiled IR: Lean 4 (stock) output, trace.Compiler.saveImpure for Demo.map._redArg, abridged
      | List.cons =>
        let head.3 := oproj[0] x.1;
        let tail.4 := oproj[1] x.1;
        jp resetjp.5 _x.6 isShared.7 : tobj :=
          …
          cases isShared.7 : tobj
          | Bool.false =>
            oset _x.6 [1] := _x.9;
            oset _x.6 [0] := _x.8;
            goto reusejp.10 _x.6
          | Bool.true =>
            let reuseFailAlloc.12 := ctor_1[List.cons] _x.8 _x.9;
            goto reusejp.10 reuseFailAlloc.12;
        let isSharedCheck.13 := isShared x.1;
        …
```

When the input cell is exclusive, the new list is written into the old cells with `oset`, and no memory is allocated. When it is shared, the code increments the head and the tail, decrements the cell, and allocates a fresh cell. Chapter 1's heartbeats count allocations, so the same call costs different heartbeats depending on how its argument is shared.

> **Figure 7.2 — Reset and reuse in `Demo.map._redArg`** *(interactive)*
>
> - **Concept:** the same compiled function updates an unshared list in place and copies a shared one.
> - **Initial state:** a three-cell list `[1, 2, 3]` built at run time and held by one reference, and the result of `Demo.map._redArg (· * 10)` drawn beside it: the same three cells, now holding `10, 20, 30`, with a counter "list cells allocated: 0".
> - **Control:** one toggle, "input shared". On, a second reference arrow points at the input list; the result becomes three new cells in rust, the input keeps `1, 2, 3`, and the counter reads 3.
> - **Caption:** An exclusive list is reused cell by cell; a shared one is copied.
> - **By hand:** 3 cells × 1 allocation each = 3 list-cell allocations when shared; 3 × 0 = 0 when exclusive. The counter leaves out what `f` allocates, nothing for `· * 10` on small numbers; a list compiled as a persistent literal would never count as exclusive.

Boxing follows from Lean's uniform representation. Closures and polymorphic code pass every value as one word, `lean_object *`, while compiled code passes scalars unboxed. A function with scalar parameters therefore gets a `_boxed` variant that takes and returns boxed values:

```
-- Compiled IR: Lean 4 (stock) output, trace.compiler.ir.result for a function with UInt32 parameters
    def addMul._boxed (x_1 : tobj) (x_2 : tobj) (x_3 : obj) : tobj :=
      let x_4 : u32 := unbox x_1;
      dec x_1;
      let x_5 : u32 := unbox x_2;
      dec x_2;
      let x_6 : u32 := addMul x_4 x_5 x_3;
      dec x_3;
      let x_7 : tobj := box x_6;
      ret x_7
```

The types are those of Lean's IR. `obj` is a pointer to a heap object, `tobj` a pointer or a tagged scalar, and `tagged` always a tagged scalar. `u8` to `u64`, `usize`, `float` and `float32` are unboxed scalars, and `◾` is an erased value. On a 64-bit platform, a `UInt32` boxes into a tagged word without allocating; a `UInt64`, a `USize`, a `Float` or a `Float32` needs a heap object.

> **Core invariant:** reuse never changes a result. An `oset` writes only into a cell whose reference count shows that nothing else can observe it.

## IR, C and module initializers

After the impure phase, `IR.toIR` lowers each declaration into Lean's IR, the *λRC* language of Ullrich and de Moura's *Counting Immutable Beans*. `IR.compile` checks the result and adds it to an environment extension, where the interpreter finds it. The IR is saved with the module: in its `.olean`, or, for a file of Lean's module system, in a separate `.ir` file.

C comes from the impure LCNF, not from the IR. `EmitC.lean` writes one C function per declaration, with names mangled from Lean names. Here is the start of the reuse path of `Demo.map._redArg`:

```c
// Lean 4 (stock) output: lean -c Map.c, abridged
v_isSharedCheck_14_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_14_ == 0)
{
v___x_7_ = v_x_2_;
v_isShared_8_ = v_isSharedCheck_14_;
goto v_resetjp_6_;
}
…
lean_ctor_set(v___x_7_, 1, v___x_10_);
lean_ctor_set(v___x_7_, 0, v___x_9_);
```

Each module also gets an initializer, here `initialize_Map`. It runs once per process: it initializes the module's imports first, then computes the module's constants and runs its `[init]` declarations. A program or a library that loads compiled modules calls these initializers in import order.

The C compiler is outside Lean. `leanc` is a small wrapper that runs the toolchain's `clang` with Lean's include and library flags. `lean --bc` writes LLVM bitcode through `EmitLLVM.lean`, but only in a build configured with LLVM. With the module system, Lean can also postpone code generation for definitions that are not `meta` to a separate process, `leanir`, which Lake can run.

## Lean's IR interpreter

`ir_interpreter.cpp` runs IR directly. Its design comment states the trade-off: "we strive for simplicity instead of performance and thus reuse the existing compiler IR instead of inventing something like a new bytecode format."

Its machine is a homogeneous stack of values, each an unboxed scalar or an object pointer, with the IR types saying which. IR variables map to stack slots relative to a base pointer, and join points live on a stack of their own. The IR comes straight from the environment extension that `IR.compile` filled.

Whenever it can, the interpreter switches to native code. For a function it calls, it looks up the mangled name of the function's `_boxed` variant in the running executable, with `dlsym`, and the function's own name when there is no boxed variant. When it finds one, it boxes the arguments, calls the native code and unboxes the result. The option `interpreter.prefer_native`, on by default, controls this for ordinary declarations; `extern` and `[init]` declarations are always looked up.

The other direction needs a trick. Native code that receives an interpreted function, say as the `f` of a native `List.map`, cannot call IR. The interpreter hands it a *stub closure* instead: a native closure whose code re-enters the interpreter with the declaration to run.

> **Figure 7.3 — Calls between interpreted and native code** *(static)*
>
> - **Concept:** the interpreter reaches native code through boxed entry points, and native code reaches interpreted code through stub closures.
> - **Content:** left, an interpreter frame calling `UInt64.add` natively: arrows "box, box" into `UInt64.add._boxed`, and "unbox" back. Right, a native `List.mapTR` holding a closure: the closure's code pointer leads to a stub that re-enters the interpreter with the interpreted function `f`.
> - **Caption:** Every crossing between the two worlds goes through boxed values.
> - **By hand:** a native function with two `UInt64` parameters and a `UInt64` result costs the interpreter 3 heap boxes, so 3 allocations.

Lean's C++ interpreter is created afresh whenever no interpreter is active on the thread for the same environment: for an `#eval`, an `[init]` declaration, or a stub closure called from native code. Each new interpreter starts with an empty cache of evaluated constants and an empty table of symbol lookups, which it fills from a process-wide cache of native symbols.

Lake's `precompileModules` option is the stock way around the interpreter. Lake compiles a package's modules to C, builds a shared library with `clang`, and loads it as a plugin, so their functions are found by `dlsym` like Lean's own.

## Design alternatives for running code

**Interpreters.** A tree-walking interpreter over an existing IR, like Lean's, costs nothing to build but pays for every node it visits. A bytecode virtual machine compiles functions into a compact instruction stream first; Lean's pull request 15557, after v4.36.0, proposes one.

**Compilers at run time.** Copy-and-patch compilation stitches precompiled machine-code templates together, trading code quality for compilation speed (Xu and Kjolstad, 2021). Cranelift and LLVM generate real machine code: Cranelift compiles quickly with a simple optimizer, LLVM slowly with a strong one.

**Compilers ahead of time.** Lean's own route is C through `clang`: optimized native code, at the price of a C toolchain and a native library per package.

**Intermediate forms.** A-normal form, continuation-passing style and SSA express the same control flow differently. Join points, local continuations that are always called in tail position, give A-normal form most of the power of continuations at no allocation cost (Maurer and others, 2017). LCNF and Lean's IR both use them.

**Memory management.** Lean inserts reference counts at compile time and infers borrowed parameters, as *Counting Immutable Beans* describes (Ullrich and de Moura, 2019). Perceus extends the idea with precise, garbage-free counting and reuse (Reinking and others, 2021).

Four obvious shortcuts fail for measured reasons:

- **Compiling every function that runs.** slean's JIT compiles a function, by default, once its count reaches 4,096 runs. At 1,024, the many short functions of interpreted tactic code were compiled without winning the time back: a Mathlib file of eight tactics ran 5.15–5.33 G instructions, against 4.88 G without the JIT.
- **Optimizing code compiled at run time.** Cranelift's optimizations cost time for every function a process compiles, and gain little on IR that Lean's compiler has already optimized. slean optimizes only code compiled ahead of time.
- **Inline reference counting everywhere.** Inline `inc` and `dec` code gives Cranelift several times the instructions to compile. By default, slean's JIT counts references inline only in batches of up to 64 IR instructions, the hot loops of `#eval` programs, and calls shared helpers in larger ones.
- **Rust data for LCNF.** Converting LCNF to Rust structures at the boundaries would rebuild Lean objects that saved phases and user passes need as Lean objects, and hand Lean code copies where it compares by pointer. slean keeps LCNF as Lean objects.

## The compiler in slean

slean's code generator, the crates `slean-compiler` and `slean-compiler-ir`, is a line-by-line Rust rendering of Lean's `Lean.Compiler`: LCNF, its passes, the IR and the C emitter. Its requirement is byte-identical output: the same `.ir` and `.c` files and the same compiler data in `.olean` files as Lean's.

Byte-identical output is stricter than equal programs: the same declarations, names and order in every file. Where Lean returns an argument unchanged, the Rust code must return the very same object, because Lean code compares by pointer. Hash maps whose order is observable must be iterated in Lean's order. The fifth deep dive describes how the code generator meets these rules, and what they cost.

## The interpreter, JIT and native libraries in slean

slean runs IR with its own engine, `slean-ir`, in place of Lean's C++ interpreter. It has three tiers:

1. An interpreter, a Rust rendering of `ir_interpreter.cpp` over IR decoded once into frame slots, interned function ids and join-point tables.
2. A JIT compiler, on by default, which compiles a function with Cranelift once its count reaches 4,096 runs, the default threshold, together with the callees the interpreter has run.
3. Ahead-of-time libraries, on by default, which compile every module of a workspace's packages with Cranelift and link the objects into one base library per workspace, plus an overlay after edits.

> **Figure 7.4 — Four ways slean runs a compiled Lean function** *(static)*
>
> - **Concept:** the same IR can run interpreted, compiled at run time or compiled ahead of time, and a plugin brings machine code built elsewhere.
> - **Content:** four lanes from one IR declaration: "interpreter" (decoded on first call); "JIT" (Cranelift at 4,096 runs by default, unoptimized, in memory); "AOT library" (Cranelift per module, optimized, one base library per workspace plus an overlay, loaded only while current); "plugin" (a library built from C by Lean's toolchain, with missing functions supplied by a shim compiled from IR). Each lane notes who compiled the code and when.
> - **Caption:** The first three tiers run slean's compilations of the same IR; a plugin runs machine code built elsewhere.
> - **By hand:** a function run 10,000 times, compiled alone at its 4,096th run, is interpreted 4,095 times and runs natively 5,905 times.

The tiers must agree with the interpreter on every result, output and error message. The JIT is on by default: on all of Mathlib's modules, with import images off, slean gave the same results with it as without it, at 134,238 G instructions against 137,812 G, 2.6% fewer.

The ahead-of-time libraries are on by default too: on all 8,713 Mathlib modules, a build with them gave the default build's results with 12% less CPU than the reference run. The first deep dive compares whole runs of the interpreter with stock `lean`.

Heartbeats are the hard part of running Lean code in another engine. Lean's limits are written against the allocations of Lean's own interpreter. slean's specification requires its evaluation never to charge more on a command whose count is stable, and allows compiled code to charge fewer. That is a requirement, not measured equality: a whole command also counts the allocations of slean's Rust elaborator, and on slean's heartbeat test files one command counts 3,164 against 2,078 for a Lean release.

> **Core invariant:** a faster tier must not change what a program prints or returns. The JIT and the ahead-of-time libraries compile the IR the interpreter runs, and call back into the interpreter for anything they do not compile.

Native code also changes the trust story. Lean loads plugins and precompiled libraries as files and runs their machine code. slean's memory-safety specification treats the libraries slean caches itself as data: one is loaded only when its seal, made with a per-user key, matches its bytes. A seal authenticates bytes under that key; it does not show which compiler built them or that their code is correct, and a plugin the user loads explicitly still runs its own machine code.

## The deep dives in this chapter

1. **[The IR interpreter in slean-ir](01-interpreter.md)**: decoding IR into frames, finding native code, re-entering from stub closures, and allocating what Lean's interpreter allocates.
2. **[Cranelift compilation of hot IR functions](02-cranelift-jit.md)**: what counts as hot, batches of callees, Lean's C calling convention, and the costs that decide when compilation pays.
3. **[Ahead-of-time libraries for packages](03-aot-libraries.md)**: one library per workspace, early cutoff per module, overlays for edits, lazy symbol slots and static heartbeats.
4. **[Native plugins, shims and sealed libraries](04-native-plugins.md)**: plugins on a binary without Lean's compiled code, `precompileModules` without `clang`, and loading only sealed files.
5. **[Byte-identical LCNF and IR passes in Rust](05-exact-compiler.md)**: Lean objects behind views, preserved sharing, and the undo trails that keep large definitions linear.

## Sources

- Lean 4 v4.36.0:
  - [src/Lean/Compiler/LCNF/Passes.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/Passes.lean): the pass list, its phases and `@[cpass]`.
  - [src/Lean/Compiler/LCNF/Main.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/Main.lean): `PassManager.run`, postponed compilation and the hand-off to `IR.toIR`.
  - [src/Lean/Compiler/LCNF/ResetReuse.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ResetReuse.lean), [src/Lean/Compiler/LCNF/InferBorrow.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/InferBorrow.lean), [src/Lean/Compiler/LCNF/ExplicitBoxing.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ExplicitBoxing.lean), [src/Lean/Compiler/LCNF/ExplicitRC.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ExplicitRC.lean), [src/Lean/Compiler/LCNF/ExpandResetReuse.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ExpandResetReuse.lean) and [src/Lean/Compiler/LCNF/CoalesceRC.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/CoalesceRC.lean): the memory passes.
  - [src/Lean/Compiler/LCNF/EmitC.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/EmitC.lean): C emission and module initializers.
  - [src/Lean/Compiler/IR/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/IR/Basic.lean) and [src/Lean/Compiler/IR.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/IR.lean): IR types and `IR.compile`.
  - [src/Lean/Compiler/IR/EmitLLVM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/IR/EmitLLVM.lean) and [src/Lean/Shell.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Shell.lean): `--bc`.
  - [src/library/ir_interpreter.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/ir_interpreter.cpp): the interpreter, native lookup and stub closures.
  - [src/Leanc.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Leanc.lean) and [src/LeanIR.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanIR.lean): `leanc` and `leanir`.
  - [src/Init/Data/List/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/List/Basic.lean): `List.mapTR` and `map_eq_mapTR`.
  - [leanprover/lean4 pull request 15557](https://github.com/leanprover/lean4/pull/15557): a bytecode interpreter, after v4.36.0.
- slean:
  - [specs/019-compiler/spec.md](https://github.com/vjeux/slean/blob/main/specs/019-compiler/spec.md): byte-identical output, Lean objects for LCNF, preserved sharing.
  - [specs/015-interpreter-jit-aot/spec.md](https://github.com/vjeux/slean/blob/main/specs/015-interpreter-jit-aot/spec.md): the interpreter, JIT and libraries, their defaults and the Mathlib measurements.
  - [specs/003-memory-safety/spec.md](https://github.com/vjeux/slean/blob/main/specs/003-memory-safety/spec.md): no native code from files.
  - [crates/slean-compiler/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-compiler/src/lib.rs) and [crates/slean-compiler-ir/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-compiler-ir/src/lib.rs): the code generator in Rust.
  - [crates/slean-ir/src/interp.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/interp.rs): the interpreter and the JIT threshold.
  - [crates/slean-ir/src/jit/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/mod.rs): Cranelift settings and reference-counting helpers.
  - [crates/slean-ir/src/jit/seal.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/seal.rs): sealed libraries.
  - Change records: [5712be52c](https://github.com/vjeux/slean/commit/5712be52c) (the JIT threshold) and [43aece5b](https://github.com/vjeux/slean/commit/43aece5b) (heartbeats against a Lean release).
- Projects and papers:
  - [bytecodealliance/wasmtime: cranelift](https://github.com/bytecodealliance/wasmtime/tree/b3e41b606e082e98c8de485942a5543ed6800c8c/cranelift), at commit b3e41b606e08.
  - Sebastian Ullrich and Leonardo de Moura, [*Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming*](https://arxiv.org/abs/1908.05647), IFL 2019.
  - Alex Reinking, Ningning Xie, Leonardo de Moura and Daan Leijen, [*Perceus: Garbage Free Reference Counting with Reuse*](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/), PLDI 2021.
  - Luke Maurer, Paul Downen, Zena M. Ariola and Simon Peyton Jones, [*Compiling without continuations*](https://www.microsoft.com/en-us/research/publication/compiling-without-continuations/), PLDI 2017.
  - Haoran Xu and Fredrik Kjolstad, [*Copy-and-Patch Compilation*](https://arxiv.org/abs/2011.13127), OOPSLA 2021.
