# Byte-identical LCNF and IR passes in Rust

*Chapter 7, deep dive 5. Status: on. slean's code generator, `slean-compiler` and `slean-compiler-ir`, renders Lean's `Lean.Compiler` in Rust, file by file, and its output must be Lean's byte for byte.*

## Output that other tools read

The backbone of this chapter followed `Demo.map` through LCNF, IR and C. Every stage leaves files behind: the `.c` file, the `.ir` file of a module-system module, and the compiler's data inside the `.olean`, the saved LCNF of each phase and the IR extension. Lake hashes those files, and other packages import them.

slean's code generator therefore has a stricter goal than compiling correctly. For every module of Lean's own build, the `.ir` and `.c` files and the compiler data in `.olean` files must be byte-identical to the ones Lean writes. Equal programs are not enough: two compilers that produce equivalent but different C would give different files, different hashes, and rebuilds.

## LCNF stays made of Lean objects

The natural Rust design would convert LCNF into Rust structures, run the passes, and convert back. slean's specification rejects it for two reasons:

1. **LCNF escapes to Lean code.** The saved phases go into `.olean` files, and passes that users install with `@[cpass]` run between the built-in ones. Both need real Lean objects.
2. **Conversion changes identity.** Lean code compares LCNF objects by pointer, in the `update…!` functions, and keeps the original where nothing changed. Rebuilding objects from Rust data would hand Lean code copies where it expects the originals, and allocate them, unless the encoder tracked where every node came from.

So LCNF declarations, code, parameters and values stay Lean objects, read and built through generated *views*: typed Rust accessors over Lean's constructors. Only the passes' internal state, the simplifier's state, the analyses of join points and dead branches, the specializer's caches, is plain Rust, and it is never stored where Lean code can read it.

> **Core invariant:** a pass returns the object graph Lean's pass returns, sharing included. Where Lean returns an argument unchanged, the Rust code returns the very same object.

## Sharing, object by object

Lean's compiled code is careful about identity in ways the source does not show. Three patterns recur:

- **Updates that change nothing.** Lean's `update…!` functions compare the new fields with the old ones by pointer and return the original object when nothing changed. The Rust code makes the same pointer comparisons.
- **Empty traversals.** `Array.mapM` over an empty array returns the array it was given, not a new empty one.
- **Closed terms.** Lean's compiler turns a constant subterm of compiled code into one static object, shared by every call. The Rust code uses one object per site too.

The third pattern is the subtlest. In `Arg.toLetValue`, the `#[]` is a static object of Lean's compiled C, with reference count 0, so every result shares it and no call allocates an array:

```lean
-- Lean 4 (stock): src/Lean/Compiler/LCNF/Basic.lean, Arg.toLetValue
def Arg.toLetValue (arg : Arg pu) : LetValue pu :=
  match arg with
  | .fvar fvarId => .fvar fvarId #[]
  | .erased | .type .. => .erased
```

The Rust code builds the same value with `closed!`, which creates the object once and hands out the same object every time:

```rust
// slean (Rust): crates/slean-compiler/src/lib.rs, closed!
macro_rules! closed {
    ($ty:ty, $init:expr) => {{
        static CELL: std::sync::OnceLock<lean_obj::Shared<$ty>> = std::sync::OnceLock::new();
        CELL.get_or_init(|| lean_obj::Shared::new($init))
            .get()
            .clone()
    }};
}
```

```rust
// slean (Rust): crates/slean-compiler/src/lcnf/basic_ports.rs, arg_to_let_value, abridged
            ArgView::Fvar { fvar_id } => {
                LetValue::fvar(fvar_id.clone(), crate::closed!(LArray<Arg>, LArray::new()))
            }
```

A fresh empty array per call would allocate on every call where Lean's compiled code allocates nothing, and Lean's heartbeats count allocations. The written file would not show the difference: Lean's compactor merges structurally equal constructors, arrays and strings, so equal values are stored once either way.

> **Figure 7.12 — One closed term against a fresh object per call** *(static)*
>
> - **Concept:** a closed term costs no allocation per call; a fresh object costs one, although the compactor stores a single array either way.
> - **Content:** left, three `LetValue.fvar` objects pointing at one static `#[]`, with a counter "arrays allocated: 0". Right, the same three objects each pointing at its own `#[]`, with "arrays allocated: 3". Under both sides, the written file holds one array.
> - **Caption:** Sharing the closed term saves an allocation per call; the file is the same either way.
> - **By hand:** 3 calls allocate 0 arrays with the static object and 3 with fresh ones; the compactor merges the 3 equal arrays into 1, as it stores the shared one once.

Order is part of the output too. Where a pass iterates a hash map and the order can be observed, in a trace or in the code it generates, the Rust map must be iterated in the order of Lean's map, keyed and laid out as Lean's.

## Persistent sets and undo trails

Lean's sets and maps are persistent: inserting into one returns a new set that shares almost everything with the old. A pass can therefore keep "the variables in scope" as a set, extend it at every binder, and drop the extension when it leaves the binder, all at the cost of one insertion.

A Rust rendering that copies the set at every binder gets the same answers at a very different cost. A chain of N `let`s then holds N copies of sizes 1 to N, alive at once:

> **Figure 7.13 — Scope sets as copies and as an undo trail** *(interactive)*
>
> - **Concept:** copying a scope set per binder is quadratic; extending one set and undoing on exit is linear.
> - **Initial state:** a chain of 4 `let` bindings. Left, four boxes holding the scope copies, of sizes 1, 2, 3 and 4. Right, one set of 4 entries with an undo trail of 4 marks beside it. Counters: "set entries held: 10" on the left; "set entries held: 4, undo marks: 4" on the right.
> - **Control:** one slider for the number of bindings N, from 1 to 1,000. The left counter follows N(N+1)/2; the right one shows N entries and N marks.
> - **Caption:** At 1,000 bindings, the copies hold half a million set entries; the one set holds a thousand, beside a thousand undo marks.
> - **By hand:** N = 4 gives 1 + 2 + 3 + 4 = 10 set entries copied, against 4 entries and 4 marks; N = 1,000 gives 1,000 × 1,001 / 2 = 500,500, against 1,000 and 1,000.

slean's rule is to extend a scope set in place and restore it through an undo trail: insert, run, remove what was new. A Lean map that a pass updates is taken out of its structure first, as Lean's compiled code resets the structure, so the update is not a copy of a shared map.

On a generated list literal, removing the copies changed the complexity class. They sat in three places, all fixed together: the scope sets of instance pulling, the scope sets of the LCNF checker, and the parameter map of borrow inference.

| List literal entries | Copies | Undo trails, map updated in place | Stock Lean |
|---|---|---|---|
| 1,000 | 1.65 s, 666 MB | 1.02 s, 422 MB | 0.93 s, 526 MB |
| 4,000 | 11.8 s, 4.84 GB | 4.05 s, 501 MB | 3.87 s, 679 MB |
| 10,000 | 120 s, 28.1 GB | 13.0 s, 818 MB | 10.9 s, 991 MB |

*A definition `def table : List (Nat × String) := [...]`, wall time and peak memory of the whole file, as reported in slean's change record; the 10,000-entry run with copies was measured on another machine.*

## The local context in Rust

LCNF's compiler state keeps a local context of six `Std.HashMap`s, updated at every binder that internalization copies or a pass drops, and read for every variable the simplifier follows. On `Lean.Elab.App`, those updates and lookups took 4.6% of the instructions. So during a compiler run that Rust starts, slean holds the local context in Rust instead.

The Rust maps are *exact mirrors*: the same bucket count, the same cells in each bucket in the same order, the same size, as the inserts and erases would give Lean's maps. Wherever Lean code reads the local context as a value, in a message or the pretty printer, the `LCtx` built from the mirrors is the one Lean would hold.

A pass that users installed, or Lean code that reads or writes the state itself, runs with the real `LCtx` in the state, and what it leaves there is taken back. Any other read of the state's field during such a run fails loudly rather than seeing a stale value.

Measured on `Lean.Elab.App` at one job, the mirrors took the module from 28.22 G to 27.76 G instructions, 1.6% fewer, with its C output byte-identical.

## Limits of the byte-identical compiler

- **Speed is bounded by Lean's algorithms.** The code generator may not change what the passes do, so its gains come from data structures, such as faster hashing of local variable ids in borrow inference: 6.2% fewer instructions on lean-bench's `Codegen` benchmark.
- **The IR phase is still superlinear on huge definitions.** On the list literal above, the IR phase took 0.58 s at 4,000 entries and 2.53 s at 8,000.
- **Hash maps must match Lean's layout where order shows.** A Rust map with its own iteration order is allowed only where no output observes the order.
- **User passes see Lean objects.** Passes installed with `@[cpass]` run between built-in ones, so every phase boundary keeps LCNF as Lean objects, whatever it would cost to convert.

## Sources

- slean:
  - [specs/019-compiler/spec.md](https://github.com/vjeux/slean/blob/main/specs/019-compiler/spec.md): exact output, LCNF objects as views with sharing preserved, pass-internal state, scope sets and the local context in Rust.
  - [crates/slean-compiler/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-compiler/src/lib.rs): `closed!`.
  - [crates/slean-compiler/src/lcnf/basic_ports.rs](https://github.com/vjeux/slean/blob/main/crates/slean-compiler/src/lcnf/basic_ports.rs): `arg_to_let_value`.
  - [crates/slean-compiler-ir/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-compiler-ir/src/lib.rs): the IR, the impure-phase passes and C emission in Rust.
  - Change records: [cb218c6d](https://github.com/vjeux/slean/commit/cb218c6d) (undo trails, with the list-literal measurements), [1ff2e101](https://github.com/vjeux/slean/commit/1ff2e101) (no scope copies in join points), [bf8cbb8e](https://github.com/vjeux/slean/commit/bf8cbb8e) (the local context mirrored in Rust) and [9d42c0d0](https://github.com/vjeux/slean/commit/9d42c0d0) (hashing in borrow inference).
- Lean 4 v4.36.0:
  - [src/Lean/Compiler/LCNF/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/Basic.lean): `Arg.toLetValue` and the `update…!` functions.
  - [stage0/stdlib/Lean/Compiler/LCNF/Basic.c](https://github.com/leanprover/lean4/blob/v4.36.0/stage0/stdlib/Lean/Compiler/LCNF/Basic.c): the compiled `Arg.toLetValue` and its static `#[]`.
  - [src/runtime/compact.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/compact.cpp): the compactor, which merges structurally equal objects.
  - [src/Lean/Compiler/LCNF/PhaseExt.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/PhaseExt.lean): the saved phases.
  - [src/Lean/Compiler/LCNF/LCtx.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/LCtx.lean): the local context of six hash maps.
