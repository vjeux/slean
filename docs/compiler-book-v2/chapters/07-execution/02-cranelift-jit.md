# Cranelift compilation of hot IR functions

*Chapter 7, deep dive 2. Status: on by default; `SLEAN_JIT=0` turns it off. The JIT compiles IR into the running process with Cranelift, and every result must be what the interpreter alone gives.*

## Interpreted code worth compiling

The first deep dive's interpreter runs any IR, but it pays for every operation. Some interpreted code runs millions of times: the loops of an `#eval` program, or the inner functions of a tactic that every proof in a file uses. Compiling that code to machine code removes the dispatch and the boxing.

Compiling has a price, paid in the same process before the compiled code runs at all. A just-in-time compiler is worth its cost only for functions that will run long enough to win it back, and it cannot know in advance which ones those are. slean's JIT answers with a count.

## A count of 4,096 runs

The interpreter counts *runs* of each function: an interpreted call, or one iteration of a loop written as a self tail call. It updates the count before it looks for compiled code, and the run that reaches the threshold starts the compilation:

```rust
// slean (Rust): crates/slean-ir/src/interp.rs, Interp::note_run, abridged
    fn note_run(&self, code: &Code) {
        if !code.params.is_empty()
            && code.jit.get().is_none()
            && code
                .calls
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
                + 1
                == jit_threshold()
        {
            …
            self.env.jit_compile(code, &known);
            …
        }
    }
```

When that compilation succeeds, the run that started it already executes natively. A function called 10,000 times, compiled alone at the threshold, is interpreted 4,095 times and runs natively 5,905 times. A loop under way in the interpreter switches at its next self tail call instead.

A constant, a function without parameters, runs once per interpreter and is never compiled by this JIT. The threshold, `SLEAN_JIT_THRESHOLD`, defaults to 4,096. A comment beside it records the choice, with two workloads that pull in opposite directions:

| Threshold | Mathlib file of 8 tactics | lean-bench `core/interpreter` |
|---|---|---|
| 1,024 runs | 5.15–5.33 G instructions | 12.56 G instructions |
| 4,096 runs | 4.88 G | 12.63 G |
| 16,384 runs | 4.89 G | 12.94 G |
| JIT off | 4.88 G | — |

*`import Mathlib` from an import image plus the tactics `positivity`, `ring`, `linarith`, `nlinarith`, `norm_num`, `field_simp` and `gcongr`, without ahead-of-time libraries, and the interpreter benchmark; three runs each on one machine, as reported in slean's change record and the code's comment. A dash marks a run not measured.*

At 1,024, the many short functions of interpreted tactic code cross the threshold and are compiled without winning the time back, so the tactic file runs slower than with no JIT at all. At 4,096, the tactic file costs what it costs without the JIT, while the benchmark's hot loops are still compiled, a few iterations later. The default is the best of the three settings on these two workloads, not an optimum measured for all code.

> **Figure 7.7 — The JIT threshold on two workloads** *(interactive)*
>
> - **Concept:** a low threshold compiles short tactic functions that never repay compilation; a high one delays hot loops.
> - **Initial state:** two bars on one instruction axis, the tactic file and `core/interpreter`, at a threshold of 4,096: 4.88 G and 12.63 G, with a dashed line at 4.88 G marking the tactic file without the JIT.
> - **Control:** one slider over the thresholds 1,024, 4,096 and 16,384. Moving to 1,024 lifts the tactic bar above the dashed line to 5.24 G, the midpoint of its measured range of 5.15–5.33 G, drawn as an error bar; moving to 16,384 lifts the benchmark bar to 12.94 G.
> - **Caption:** On these two workloads, 4,096 avoids the tactic file's compilation cost and barely delays the benchmark.
> - **By hand:** at 1,024 the tactic file costs 5.15 / 4.88 ≈ 1.06 to 5.33 / 4.88 ≈ 1.09, 6–9% more than without the JIT, and (5.15 + 5.33) / 2 = 5.24 at the midpoint; at 16,384 the benchmark costs 12.94 / 12.63 ≈ 1.025, 2.5% more than at 4,096.

## Batches of callees

Compiling one function alone would leave it calling back into the interpreter for every callee. A *batch* compiles the function that reached the threshold together with its callees, transitively, that this interpreter resolved and has run at least once and that have no native code yet. Each function comes with its `_boxed` wrapper when that declaration exists, whether or not the wrapper ran. The search stops adding callees once the batch lists 4,096 functions; a last callee and its wrapper can take it to 4,097.

A function the interpreter never ran stays out: compiled code calls it through an entry slot, which goes to the interpreter until the function is compiled in its turn. A function can therefore become native before its own count reaches the threshold, as the callee of a hotter caller.

Four rules keep batches correct:

1. **Only resolved functions.** A batch looks up only the functions this interpreter resolved, and the boxed wrappers they have. Looking up another one could wait for environment state that the running code has yet to produce.
2. **The root must be available.** A declaration of the current file is compiled only once that file's kernel-checked environment is ready, and a function another batch is compiling is left to that batch. In either case, the batch is dropped and the function's count starts again from zero.
3. **Wrappers come along.** A function is compiled together with its `_boxed` wrapper when that declaration exists. The interpreter enters compiled code only through a wrapper, or through an entry that takes and returns only objects.
4. **No function twice.** Batches compiling at once on several threads hold the functions they compile in a process-wide set. Another batch leaves those out and calls them through their entry slots, which are patched once they are compiled.

A batch that fails to compile marks its functions as not compilable, and they stay in the interpreter for the rest of the process.

> **Core invariant:** compiled code never needs anything the interpreter has not already produced. A batch holds only functions the interpreter resolved, the ones it ran and the wrappers they have, and everything else stays reachable through the interpreter.

Hot code switches over at once. Once a function is compiled, a stub closure or a call slot resolved before the compilation runs the native code. A loop under way in the interpreter continues natively at its next iteration: the self tail call calls the native code and returns its result.

## Lean's C calling convention

Compiled functions use the calling convention of Lean's C backend, as `EmitC.lean` writes it:

- parameters of their C types, with `void` parameters omitted;
- a `lean_object **` array for boxed functions of more than 16 parameters;
- the IR's own `_boxed` declarations for closures and the boxed entry.

The JIT registers each compiled function under its C symbol, where the interpreter's native lookup finds it. Compiled code calls functions that have native code directly, Lean's compiled libraries or functions compiled earlier, and reaches the rest through trampolines into the interpreter. So a module can be compiled on its own, whatever its imports are.

The fast paths of `lean.h` are inlined: reference counting, boxing, constructor fields. Everything else calls the runtime by name: the allocators, slow paths, big-number fallbacks and initialization entry points. A binary without Lean's compiled code must export every name on that list.

## Entry slots and calls back into the interpreter

A callee left out of a batch is called through an *entry slot*: one word per function, 0 while the function runs in the interpreter, its native address once it is compiled. Compiled callers read the slot at every call:

```rust
// slean (Rust): crates/slean-ir/src/jit/mod.rs, EntrySlot (doc comments omitted)
struct EntrySlot {
    _code: Arc<crate::code::Code>,
    addr: std::sync::atomic::AtomicUsize,
}
```

While the slot is 0, the call goes through a trampoline into the interpreter, `slean_ir_rt_call`, with the arguments as frame values. Two more trampolines serve constants and partial applications: a constant without native code is computed by the interpreter once and kept in a cell of the calling code, and a partial application of such a function is built by the interpreter.

Interpreter errors cross compiled frames too. An error is a Rust panic, and unwinding it through machine code needs unwind information for every frame. The JIT therefore keeps frame pointers, emits unwind information for every function it compiles, and registers it with the system unwinder, so an error raised in interpreted code called from compiled code reaches its handler as it would without the JIT.

## The cost of compilation

Compilation runs in the process that needs the code, so every millisecond of it counts against the interpreter time it saves. Three settings follow:

```rust
// slean (Rust): crates/slean-ir/src/jit/mod.rs, cranelift_settings, abridged
    [
        ("use_colocated_libcalls", "false"),
        ("is_pic", b(pic)),
        ("opt_level", if pic { "speed" } else { "none" }),
        ("unwind_info", "true"),
        ("preserve_frame_pointers", "true"),
        ("enable_verifier", b(verify)),
    ]
```

1. **No optimizer in the JIT.** Code compiled just in time gets `opt_level` `none`. Cranelift's optimizations would cost time for every function a process compiles, and gain little on IR that Lean's compiler has already optimized. Position-independent object code for libraries, compiled once, keeps `speed`.
2. **No verifier in release builds.** Cranelift's IR verifier checks code without changing it, so it runs only in debug builds or when `SLEAN_CRANELIFT_VERIFY=1` asks for it.
3. **Shared helpers for reference counting.** Inline `inc` and `dec` code gives Cranelift several times the instructions to compile. By default, batches above 64 IR instructions call shared helpers instead, compiled once per process, and smaller batches, the hot loops and recursions of `#eval` programs, count inline, which the code's comment records as a few percent faster. `SLEAN_JIT_RC_INLINE_MAX` moves that bound.

Even the helpers were measured. The decrement helper calls Lean's slow path, `lean_dec_ref_cold`, from a function of its own rather than directly. A comment records why: on `core/interpreter` with helpers everywhere, that took 13.6 G instructions instead of 15.4 G.

## Compiled code on many threads

A function compiled once runs on every thread that calls it. Whatever its code keeps for later calls, the environment and options it was compiled under and the constants it loaded, is shared between threads.

Lean objects count references without atomic instructions unless they are marked multi-threaded, as values handed to a task are. Two threads updating a single-threaded count at once lose updates and free the object early. So everything compiled code keeps is marked multi-threaded:

> **Core invariant:** a counted object that compiled code keeps across calls has an atomic reference count. A constant the JIT loads is taken as a new reference and marked multi-threaded, never persistent, because marking an object persistent while another thread holds it can deadlock. Persistent objects and immediate values have no count to update.

## Results on Mathlib

The JIT is on by default. On all of Mathlib's modules, it gave the same results as slean without it, with 2.6% fewer instructions:

| Mathlib, all modules | slean without the JIT | slean with the JIT |
|---|---|---|
| Instructions | 137,812 G | 134,238 G (2.6% fewer) |
| CPU time | 33,869 s | 33,188 s |

*One binary for both modes, import images off; the same results in both runs, as reported in slean's interpreter specification.*

The gain on Mathlib is small: much of its interpreted code is short tactic functions that the threshold deliberately leaves to the interpreter. Compute-heavy code, the loops of `#eval` programs, is what the JIT is for.

## Limits of the JIT

- **Nothing is cached across processes.** JIT code lives in the process that compiled it; the next process interprets again until its own counts are reached. The ahead-of-time libraries of the next deep dive keep compiled code on disk.
- **Unoptimized code.** The JIT emits Cranelift's unoptimized output; ahead-of-time libraries compile the same IR with Cranelift's optimizer on.
- **Heartbeats may go down, never up.** Compiled code may charge fewer heartbeats than the interpreter would, which the specification allows; it must never charge more.
- **The threshold is one count.** A function's own count starts its compilation only at its 4,096th run, however long each run takes; before that, it is compiled only as a callee in another function's batch.

## Sources

- slean:
  - [crates/slean-ir/src/interp.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/interp.rs): `note_run`, `jit_threshold`, loops that switch to native code.
  - [crates/slean-ir/src/jit/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/mod.rs): `compile_hot`, batches and claims, the calling convention, `JIT_RUNTIME_IMPORTS`, `cranelift_settings` and the reference-counting helpers.
  - [crates/slean-ir/src/jit/ops.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/ops.rs): the runtime's inlined fast paths, from the header linked below.
  - [crates/slean-ir/src/code.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/code.rs): `Code::jit` and `Code::calls`.
  - [specs/015-interpreter-jit-aot/spec.md](https://github.com/vjeux/slean/blob/main/specs/015-interpreter-jit-aot/spec.md): the JIT on by default, hot code only, compilation cost, the threshold, shared compiled code, listed imports and the Mathlib measurements.
  - Change records: [5712be52c](https://github.com/vjeux/slean/commit/5712be52c) (the threshold of 4,096) and [3a96378a](https://github.com/vjeux/slean/commit/3a96378a) (callbacks into the interpreter active on the thread).
- Lean 4 v4.36.0:
  - [src/Lean/Compiler/LCNF/EmitC.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/EmitC.lean): the C calling convention.
  - [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h): the runtime's inline fast paths.
- Projects:
  - [bytecodealliance/wasmtime: cranelift](https://github.com/bytecodealliance/wasmtime/tree/b3e41b606e082e98c8de485942a5543ed6800c8c/cranelift), at commit b3e41b606e08.
