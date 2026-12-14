# Ahead-of-time libraries for packages

*Chapter 7, deep dive 3. Status: on by default; `SLEAN_AOT=0` turns it off. `slean build` compiles every module of a workspace's packages with Cranelift and links the objects into one base library for the workspace, plus an overlay after edits; slean loads them while they are current.*

## Code that is compiled every time

The JIT of the second deep dive compiles in the process that needs the code, and forgets it when the process ends. For a large library such as Mathlib, the same tactic code is interpreted, counted and compiled again in every process that elaborates a file.

The stock remedy is Lake's `precompileModules`: compile a package's modules to C, build a shared library with `clang`, and load it as a plugin. It needs a C toolchain and a separate library per package. slean compiles every package ahead of time instead, from the IR its build already has.

## One library per workspace

`slean build --aot` compiles each module's IR to an object file with Cranelift, using the calling convention and symbols of Lean's C backend. `runModInit` then finds `initialize_<package>_<Module>` in the library, and the interpreter finds every function under its usual symbol. To Lean code, a library looks like a precompiled package.

Each object sits next to the module's build products, with a *trace* that decides whether it needs recompiling:

1. the module's IR hash, Lake's `.ir.hash`;
2. the compiler that produced the object;
3. a hash of the signature of every declaration of another module that the object refers to.

An unchanged trace skips the compilation, as Lake's early cutoff skips an unchanged `.olean`. A change to a function's body elsewhere does not recompile its callers; a change to its signature does.

All the objects are linked into one base library at the workspace root, with Lake's own modules when packages import them. Objects and traces stay per module; the library is per workspace. A manifest lists each module's IR hash, and a copy is written into every participating package's library directory, so slean finds the base from any of them.

> **Core invariant:** a library is loaded only while it is current. It is loaded only when one of its members is imported and every imported member's IR hash matches the manifest's entry, the base's or the overlay's; otherwise that process runs the package's code in the interpreter and the JIT.

## Differences from the C backend

Three differences from Lean's C code stay invisible to Lean code:

- **Constants are computed at initialization through once-cells.** The IR files keep declarations sorted by name, not in declaration order. So a constant other than a closed term is computed by a once-cell when the module initializes, after its `[init]` declarations, or earlier if an `[init]` function uses it.
- **Literals are built once.** A module's string and big-number literals are built when the module initializes and made persistent, matching the interpreter, which uses the IR's own literal objects and allocates nothing for them.
- **Static objects become constants too.** Simple ground declarations, which the C backend writes as static objects, are computed like other constants.

## Lazy slots for references inside the library

Code in one module calls functions of other modules of the same library all the time. In an ordinary shared library, every such reference is a dynamic relocation, and the dynamic loader looks up each one by name when the library loads. For a library the size of Mathlib's, that is a great many symbol lookups before any code runs.

slean's objects reach the functions, variables and module initializers of other package modules through *lazy slots* instead. A slot is one zeroed word per symbol; the first use calls `slean_aot_resolve`, which looks the symbol up in the process's global scope and stores its address in the slot.

> **Figure 7.8 — A call through a lazy slot** *(static)*
>
> - **Concept:** a reference to another module of the library is resolved at its first use, then read from a slot.
> - **Content:** two calls from module `A` to a function `f` of module `B`, under an illustrative symbol `lp_pkg_B_f`. First call: load the slot, find zero, take the cold path to `slean_aot_resolve("lp_pkg_B_f")`, store the address, jump to `f`. Second call: load the slot, find the address, jump to `f`. A side note: every object that refers to the symbol defines the slot weakly, and the linker merges them into one.
> - **Caption:** The loader binds none of these references at load time; each slot is looked up once, at its first use.
> - **By hand:** 2 calls → 1 lookup; n calls → still 1 lookup.

Every object that refers to a symbol defines the slot weakly and hidden, so the linker merges them into one slot per library. When the library is linked, each object's references to its own definitions are bound outright. Only symbols that must stay preemptible keep their relocations:

1. Lean's own declarations, bound against the process when the library loads;
2. Lake's modules, which slean's `lake` also defines and whose definitions must keep interposing;
3. `@[export]` names and the library's heartbeat switch.

Resolving in the global scope matters for edits, the next section's subject. A symbol defined by an overlay library loaded before the base resolves to the overlay's definition.

## Edits and overlays

A build must not wait for a library. Without `--aot`, `slean build` returns once its modules are built and leaves the library update to a background process. Updates run one at a time, and an update superseded by a newer build stops before replacing anything. The library, its trace and its manifests are written one after another, not as one transaction; what protects a reader is the check at load time, described below.

Relinking a library of thousands of objects after every edit would cost more than the edit. An update relinks only an *overlay*: a small library of the objects that changed since the base was linked.

```rust
// slean (Rust): crates/slean-build/src/aot.rs, overlay_limit
fn overlay_limit(objects: usize) -> usize {
    (objects / 10).max(64)
}
```

The base, whose identity import images key on, is relinked only when it is missing, when another compiler built it, or when the changed objects outnumber the limit: a tenth of the objects, rounded down, or 64 if that is larger. An imported module uses the overlay's object when its IR hash is the overlay's entry, and the base's otherwise. The overlay is loaded before the base, so its symbols interpose.

> **Figure 7.9 — Base library and overlay after an edit** *(static)*
>
> - **Concept:** an edit relinks a small overlay; the base stays until the overlay grows too large.
> - **Content:** a base library of 1,000 objects in grey; after editing three modules, an overlay of 3 objects in slate, drawn in front of the base. A gauge marks the limit at 100 objects; past it, the base is relinked and the overlay disappears.
> - **Caption:** Small edits touch only the overlay.
> - **By hand:** max(⌊1,000 / 10⌋, 64) = max(100, 64) = 100, so an overlay of up to 100 changed objects is kept, and a 101st relinks the base.

Even so, the edit loop has a cost. slean's list of performance opportunities records a touched Mathlib file at 17.4 s with ahead-of-time libraries against 7.7 s without, and keeps the item open.

## Loading a library

A process that imports a package's modules decides at import time whether to use the library, in a fixed order:

1. find the manifest in the package's library directory, and compare the IR hash of every imported member with it;
2. compare the compiler key the manifest records for the library with this slean's own, so that a library another slean built is not loaded;
3. separately, check the library's seal, a keyed hash of its bytes under the user's key, refusing the library if the seal is missing or does not match;
4. load the library's shim, if a note next to it names one, rebuilding it if the cache lost it;
5. load the overlay before the base, globally, so the overlay's symbols interpose;
6. as each module is imported, let `runModInit` find and run its initializer in the library.

A library refused at steps 1 to 5, or one the dynamic loader cannot open, is not loaded, and that process runs the package's code in the interpreter and the JIT. `SLEAN_AOT_LOG` names a file that records each decision.

## Heartbeats charged statically

When the reference interpreter calls a native function, it boxes the arguments and the result, and boxing a `UInt64`, `USize`, `Float` or `Float32` allocates. Compiled code passes those values unboxed, so it would charge fewer heartbeats.

Object code therefore charges the allocations the reference would make, at each call of a function the reference runs natively:

```rust
// slean (Rust): crates/slean-ir/src/jit/aot.rs, boxing_heartbeats
pub(super) fn boxing_heartbeats(decl: &Decl) -> (usize, usize) {
    (
        decl.params().iter().filter(|p| heap_boxed(&p.ty)).count(),
        heap_boxed(decl.result_type()) as usize,
    )
}
```

The charge is guarded by a one-byte switch, `slean_aot_charge_heartbeats`, defined weakly in every object so the library has exactly one. It starts at 1, and slean may clear it after loading to run native code without charging.

## Results

On all 8,713 Mathlib modules, a build with the libraries gave the results of the default build, with 12% less CPU than the reference run for the whole build, slean's interpreter specification records. The libraries are on by default.

A library is loaded only when its seal, a keyed hash of its bytes under the user's secret key, matches. A library edited after sealing, or sealed under another key, is refused, as the fourth deep dive describes.

## Limits of ahead-of-time libraries

- **The edit loop.** A touched file still costs more with the libraries than without, by the measurement above.
- **One stale module blocks a library where it is imported.** A process that imports a changed module runs the interpreter for that library until the next update.
- **Lean's own declarations keep relocations.** References into Lean's libraries are still bound at load time, and lazy slots still pay one symbol lookup each at first use.
- **Functions the linking slean lacks need a shim.** A library that calls functions of Lean's libraries absent from slean's binary loads only with the shim of the fourth deep dive.

## Sources

- slean:
  - [crates/slean-build/src/aot.rs](https://github.com/vjeux/slean/blob/main/crates/slean-build/src/aot.rs): objects and traces, the library and its manifests, background updates, the base and the overlay, `overlay_limit`.
  - [crates/slean-ir/src/jit/aot.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/aot.rs): object code per module, constants and literals at initialization, lazy slots, `link_shared`, `boxing_heartbeats` and the heartbeat switch.
  - [crates/slean-ir/src/jit/seal.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/seal.rs): seals on cached libraries.
  - [specs/015-interpreter-jit-aot/spec.md](https://github.com/vjeux/slean/blob/main/specs/015-interpreter-jit-aot/spec.md): libraries on by default, background updates, overlays, lazy slots, heartbeats, and the Mathlib measurement.
  - [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): the edit loop with libraries.
- Lean 4 v4.36.0:
  - [src/Lean/Compiler/LCNF/EmitC.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/EmitC.lean): the symbols and initializers object code reproduces.
  - [src/library/ir_interpreter.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/ir_interpreter.cpp): the boxing the reference interpreter does around native calls.
