# The IR interpreter in slean-ir

*Chapter 7, deep dive 1. Status: on. slean-ir's interpreter runs IR in place of Lean's C++ interpreter in every slean binary; the JIT and native libraries of the next deep dives build on it.*

## Interpreted code during elaboration

The backbone of this chapter listed the code that runs while Lean checks a file. In stock Lean, much of it runs in `ir_interpreter.cpp`: every tactic, macro and elaborator defined outside Lean's own modules, every `#eval`, and the `[init]` declarations of every imported module that has no native code.

slean replaces that interpreter with its own, in the crate `slean-ir`. Its job is fixed by Lean's: it must produce the results, output and error messages that Lean's interpreter produces, including the message for a missing native implementation. Inside that constraint, it is free to be faster.

| Whole run | Stock `lean` | slean |
|---|---|---|
| lean-bench program `core/interpreter` | 203.41 G instructions, 16.78 s | 101.33 G instructions, 8.53 s |
| `import Mathlib` without import images | 7.26 G instructions | 3.79 G instructions |

*Both rows measure whole processes, not interpretation alone. First row: the benchmark program, elaboration included, run by `lean` and by an earlier slean revision, best of 3 rounds on one machine with 40 logical CPUs, from slean's performance table. Second row: the whole import, its interpreted `[init]` declarations included, from slean's list of performance opportunities.*

## Decoding IR into `Code`

Lean's interpreter walks IR objects as the compiler built them. slean-ir first turns each declaration into `Code`, a form made for execution:

1. IR variables become 0-based frame slots, so reading a variable is an index into the stack.
2. Callees become process-wide interned function ids, `FnId`, so a call needs no name comparison.
3. Join points become a table per function: Lean's join points are not recursive, and their indices are unique within a declaration.
4. Literals are precomputed, and self tail calls are marked, as the C++ interpreter detects them.

> **Figure 7.5 — `Demo.map._redArg` decoded into `Code`** *(static)*
>
> - **Concept:** decoding replaces names with indices: variables with frame slots, callees with interned ids, join points with a table.
> - **Content:** left, the IR of `Demo.map._redArg` from the backbone, with variables `x_1` to `x_12`, the call `Demo.map._redArg`, and `block_1`, `block_2`. Right, the decoded form: a frame of 12 slots numbered 0 to 11, the call as `FnId` 7 (illustrative), and a join-point table with entries 0 and 1 holding the two blocks.
> - **Caption:** Every name in the body becomes an index fixed at decoding time.
> - **By hand:** 12 variables → 12 slots, `x_1` in slot 0 and `x_12` in slot 11; 2 join points → a table of 2 entries.

Decoding is lazy. A `Code` keeps its body in a once-cell, with a closure that builds it, so a declaration is decoded on its first call, not when its module is loaded:

```rust
// slean (Rust): crates/slean-ir/src/code.rs, Code, abridged (doc comments omitted)
pub struct Code {
    pub name: Name,
    pub id: FnId,
    pub params: Box<[ParamInfo]>,
    …
    pub jit: std::sync::OnceLock<Option<JitCode>>,
    pub calls: std::sync::atomic::AtomicU32,
    body: std::sync::OnceLock<Body>,
    source: Option<BodySource>,
}
```

The other two fields serve the JIT of the next deep dive: `calls` counts runs, and `jit` holds the native code once it exists.

The interner finds an id by the address of the name object before it hashes the name. The decoder shares one name object per persistent Lean name, so most lookups never hash a name's components. Its table starts at 2¹⁶ entries, the size `import Mathlib` reaches, because growing from empty rehashed every name: about 1% of the import's cycles.

## The run loop

Running a body is a loop over blocks. Each block is a list of operations and one terminator:

```rust
// slean (Rust): crates/slean-ir/src/interp.rs, Interp::run, abridged
        let mut b: &Block = &body.entry;
        loop {
            for op in b.ops.iter() {
                self.exec(op, bp);
            }
            match &b.term {
                Term::Ret(a) => return self.arg(bp, *a),
                Term::Jmp(j, ys) => {
                    let jp = &body.jps[*j as usize];
                    …
                    b = &jp.body;
                }
                …
                Term::Throw(msg) => throw(msg.to_string()),
            }
```

A jump to a join point copies its arguments into the join point's parameter slots and continues with its block, in the same frame. A `case` reads the scrutinee's tag and picks the matching block. A self tail call evaluates all its arguments first, at the end of the stack, then copies them over the parameters and restarts the body, so a loop written as recursion runs in constant stack.

Lean's interpreter calls `check_system` at two points: when it enters a body and when a self tail call restarts one. slean's interpreter checks at the same two points, not at each `case` or jump. Its check compares the native stack pointer with a threshold and reports a deep recursion with Lean's message and the interpreter's stack trace. It is not a cancellation check or a budget on recursion depth.

## Native code and stub closures

The interpreter switches to native code where Lean's would. Lean's `lookup_symbol` looks for a callee's native code when the option `interpreter.prefer_native` is on, its default, and always for an `extern` or an `[init]` declaration. It tries the symbol of the callee's `_boxed` variant first. When there is none, the callee has no unboxed parameters, and its own symbol, or its `@[export]` name, is called as is.

Each answer is kept twice: in the interpreter's own cache and in a process-wide cache of native symbols. slean keeps the same two levels. An `extern` without a native implementation is an error with Lean's message, not a fall back to interpretation.

Two refinements keep the lookup cheap and safe:

- **Only where native code can exist.** Lean compiles a module's declarations together with its initializer. So the interpreter looks up a non-`extern` declaration's symbol only for the module being elaborated or for an import whose initializer the process defines. An `extern` is always looked up.
- **Only code slean vouches for.** A symbol name comes from a file, an `.olean` or an `.ir`, so it must not reach arbitrary C library functions such as `system` or `execve`. `lookup_native` accepts an address only inside slean's own executable, in a library slean opened or the user named, in code slean registered at run time, or among a short list of math functions.

> **Core invariant:** a symbol name read from a file reaches native code only inside slean's executable, a library slean opened or the user named, code slean registered, or the short list of math functions. A name that resolves elsewhere is refused: the declaration then runs in the interpreter if it has IR, and otherwise fails with Lean's error for a missing implementation.

Deciding whether an address lies inside the executable is itself a cost. glibc's `dladdr` scans the whole symbol table of the object, and slean's executable exports hundreds of thousands of symbols. slean instead reads the executable's loadable segments once from its ELF program headers, shifted by where the loader placed them, and tests the address against those ranges.

The opposite crossing works as in Lean. When native code receives an interpreted function, the interpreter gives it a stub closure, whose code re-enters the interpreter. The closure's fixed arguments name the environment and the declaration, so the stub runs the declaration directly, without looking it up.

## Allocating what Lean's interpreter allocates

Lean's heartbeat limits count allocations, so an interpreter that allocates differently changes when `maxHeartbeats` fires. slean's evaluation is required never to charge more heartbeats than Lean's on a command whose count is stable from run to run. Four rules in the interpreter serve that requirement:

1. **Environment queries happen where Lean's happen.** `findInterpDecl`, the boxed-name lookup, the profiler option and `interpreter.prefer_native` are Lean functions that allocate. The interpreter calls them once per interpreter and function, exactly where `ir_interpreter.cpp` does, rather than caching them across interpreters.
2. **The caller's environment is borrowed for the call.** The environment value made for an entry point refers to the caller's objects without taking references, as C++ does. A reference held during the call would make the environment shared, and Lean's in-place updates of a shared environment copy it, which allocates. Only an interpreter kept for later calls and compiled code hold references of their own.
3. **Literals are the IR's own objects.** Lean code compares some objects by address, so an object literal is returned as the IR's own object, with a new reference, as in C++. Scalars are precomputed.
4. **slean's own work is free.** Decoding and compiling IR, and the names it builds for its own lookups, run with heartbeat counting suspended.

```rust
// slean (Rust): crates/slean-ir/src/code.rs, literal_bits
pub fn literal_bits(v: &LitVal, t: Ty) -> Result<u64, String> {
    abi::without_heartbeats(|| literal_bits_core(v, t))
}
```

The requirement is a specified bound on evaluation, not a measured equality. A whole command also counts the allocations of slean's Rust elaborator, and on slean's heartbeat test files one command's count differs from a Lean release: 3,164 against 2,078. slean's compatibility specification defers exact parity outside the kernel.

## One interpreter per environment and thread

Lean's C++ interpreter is created afresh whenever no interpreter is active on the thread for the environment at hand. Importing a module runs each of its interpreted `[init]` declarations as such a call, so each started with empty caches.

slean keeps the thread's last top-level interpreter. When the next top-level call comes with the same environment and options objects, the same identity C++ tests with `is_eqp`, it reuses that interpreter, its decoded code and constant cache included. A call on another environment gets a new interpreter, and the old one is dropped.

> **Figure 7.6 — Interpreter reuse across top-level calls** *(interactive)*
>
> - **Concept:** consecutive top-level calls on one environment share decoded code and evaluated constants.
> - **Initial state:** two top-level calls in a row on the same environment, each running a function that calls five others and reads one constant. None of the six has native or compiled code, and none was decoded before. One interpreter box spans both calls; a counter reads "decoded: 6, constants evaluated: 1".
> - **Control:** one toggle, "second call on a new environment". On, the interpreter box splits in two, each with its own decoded code, and the counter reads "decoded: 12, constants evaluated: 2".
> - **Caption:** For six interpreted functions, reuse halves the decoding of two calls on one environment.
> - **By hand:** 6 functions decoded once is 6; decoded once per call, 2 × 6 = 12; the constant is evaluated once per interpreter, 1 against 2.

While it waits, a kept interpreter holds its own references to the environment and options objects. They stay alive, so no other environment can later take their addresses and be mistaken for this one.

Compiled code complicates the picture, because it belongs to the declaration and every interpreter of the process runs it. When compiled code calls back into the interpreter, for a function it does not have natively, it uses the interpreter active on its thread, whatever its environment. Using the environment it was compiled under instead could touch another session's objects from the wrong thread.

## Errors and messages

An interpreter error is a Rust panic carrying the message, raised without running the panic hook. The entry points that catch exceptions in C++, `evalConst` and `runInit`, catch these panics. An error with no such entry point above it on the thread becomes the C++ exception itself, so C++ code higher up handles it as Lean's does.

Messages follow C++ to the character. A declaration name is printed as C++'s `operator<<` prints it, components joined with dots and nothing escaped, where Lean's `Name.toString` would write `«_@»`. With the profiler on, a fresh interpreter's run is timed under the category "interpretation", as `ir_interpreter.cpp` times it.

## Limits of the interpreter

- **One step per IR operation.** Decoding removes name lookups, but the interpreter still dispatches every operation and boxes every value that crosses into native code. Hot code needs the JIT.
- **Heartbeats are bounded, not equal.** Evaluation is specified never to charge more than Lean's interpreter on a stable command; whole-command counts differ from Lean's.
- **Decoding costs at import.** Without an import image, `import Mathlib` decodes and interns the IR its `[init]` declarations run: about 2% of the import, the list of performance opportunities records.
- **Native lookups refuse foreign libraries.** A function implemented only in a library slean did not open or was not told to load runs interpreted, or fails as Lean's does when it has no IR.

## Sources

- slean:
  - [crates/slean-ir/src/interp.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/interp.rs): `Interp::run`, `with_interpreter`, `with_active_interpreter`, the `Env` queries and errors.
  - [crates/slean-ir/src/code.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/code.rs): `Code`, decoding, the function-name interner and `literal_bits`.
  - [crates/slean-ir/src/abi.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/abi.rs): `lookup_symbol`, `lookup_native` and the executable's segments.
  - [crates/slean-ir/src/capi.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/capi.rs): the environment over Lean objects, borrowed for each call.
  - [crates/slean-ir/src/name.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/name.rs): names printed as C++ prints them.
  - [specs/015-interpreter-jit-aot/spec.md](https://github.com/vjeux/slean/blob/main/specs/015-interpreter-jit-aot/spec.md): Lean's results and errors, heartbeats, one interpreter per environment and thread, native lookups, messages and profiling.
  - [specs/003-memory-safety/spec.md](https://github.com/vjeux/slean/blob/main/specs/003-memory-safety/spec.md): no native code reached from files.
  - [perf/README.md](https://github.com/vjeux/slean/blob/main/perf/README.md) and [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): `core/interpreter` and the no-image import.
  - Change records: [88d8c5f3](https://github.com/vjeux/slean/commit/88d8c5f3) (the executable's segments from its program headers), [3a96378a](https://github.com/vjeux/slean/commit/3a96378a) (compiled code calls the active interpreter), [b114527f](https://github.com/vjeux/slean/commit/b114527f) (the interner's initial size) and [43aece5b](https://github.com/vjeux/slean/commit/43aece5b) (heartbeats against a Lean release).
- Lean 4 v4.36.0:
  - [src/library/ir_interpreter.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/ir_interpreter.cpp): the C++ interpreter, its symbol lookup, stub closures and `with_interpreter`.
  - [src/Lean/Compiler/IR/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/IR/Basic.lean): the IR the interpreter runs.
