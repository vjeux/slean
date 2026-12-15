# Architecture

slean keeps Lean's logic, its small trusted kernel and its surface language, and rebuilds everything around them for speed. Instead of one process per file that starts from zero, it is one persistent, content-addressed, query-driven system.

## Ground rules

- **A small trusted kernel; everything else is untrusted and replaceable.** Speed never costs soundness. Whatever the elaborator, caches or compiled code produce, the kernel checks it, and exports can be re-checked by the independent kernels of the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena).
- **Results are pure functions of their inputs.** No hidden I/O, and the order in which a lookup saw its candidates counts as one of its inputs. This is what makes caching, sharing and parallelism safe.
- **Compatibility first.** Lean's frontend and tactics, and Mathlib's metaprograms, are Lean programs written against Lean's API. slean runs them with identical results. The reference Lean release is the oracle for every change: same messages, same declarations. That includes behaviors that look accidental, which slean reproduces exactly:
  - import order, the depth-first post-order of each file's own imports, and with it every tie among equal-priority instances and simp lemmas (reversing the ties breaks 86% of the files of a 794-file project)
  - heartbeat limits, which Lean counts in allocations

## Components

| Component | Crate | What it does |
|---|---|---|
| Terms | `slean-term` | Names, universe levels and expressions interned with 32-bit ids, hash-consed, with cached metadata. Identical terms are stored once across a whole project. |
| Kernel | `slean-kernel` | The type checker: evaluation-based reduction, native bignums, parallel checking of independent declarations. |
| Elaborator's kernel | `slean-kernel-lean` | Lean's C++ kernel ported to Rust over Lean's own objects: the kernel the elaborator calls (`addDecl`, `Kernel.whnf`, `Kernel.isDefEq`), with the C++ allocations, deterministic timeouts and exceptions, cross-checked call by call. |
| Export | `slean-ndjson` | The lean4export NDJSON format, the interface to the independent kernels: its codec, writer and reader into `slean-term`. |
| Olean | `slean-olean` | Reading and writing Lean's .olean files, so slean uses and produces the same artifacts as Lean. |
| Knowledge database | `slean-db` | One memory-mapped, content-addressed store per dependency closure. It holds interfaces (statements and exposed definitions), proofs (compressed, loaded on demand), compiled code, and prebuilt indexes (names, instances, simp lemmas, notations) paged in on lookup. It replaces importing tens of thousands of files in every process. |
| Runtime | `slean-rt` | Lean's object model, allocator, reference counting, closures, tasks, bignums and IO, behind Lean's C ABI (`lean.h`). Also heap images, which make a fully imported environment instant to load. |
| IR | `slean-ir` | Lean's intermediate representation: an interpreter, plus native compilation (Cranelift) so library tactics run as native code. |
| Frontend | `slean-core`, `slean-meta`, `slean-simp`, `slean-tactic`, `slean-elab`, `slean-grind`, `slean-sym`, `slean-parser`, `slean-pp`, `slean-compiler`, `slean-linter`, `slean-lake`, `slean-server` (and `slean-frontend`) | Rust port of Lean's implementation, structured as in [PORT-DESIGN.md](PORT-DESIGN.md): a faithful port on Lean's object model, one Rust file per Lean file, over the generated safe views (`lean-types`) and calls into compiled Lean (`lean-calls`). Rust-native data only where it never escapes to Lean code (type class search tables, `grind`'s e-graph queues, the compiler's passes, Lake's scheduler). Every module is ported: the binary links none of Lean's compiled implementation ([spec 002](specs/002-port-structure/spec.md) FR28). `Init`, `Std` and user code stay Lean, compiled and run by slean. |
| Lean objects | `slean-leanobj` | Reference-counted views of Lean's own objects (`Expr`, `Level`, `Name`) and ports of Lean's C++ expression utilities over them (instantiate, abstract, replace, equality, orders), with Lean's allocation and reference-counting behavior. Shared by the frontend and the kernel port. |
| Build | `slean-build` | Lake-compatible builds from a resident server. Parsing, statements, proofs, kernel checks and code generation are memoized queries keyed by their inputs and by what they read. Adds a shared proof cache and statements-first scheduling across cores and machines. |
| Oracle | `slean-oracle` | Compatibility and performance checks against the reference Lean. |
| CLI | `slean-cli` | The `slean` command. |

## How the pieces fit

Items marked *planned* or *in progress* are not in a release yet; [README.md](README.md) lists what ships.

1. **Storage.** Libraries open as one mapped database, not tens of thousands of .olean files; importing was 42% of a 38,409-file build. Interning removes duplicate terms across modules. (Heap images, [spec 011](specs/011-import-images/spec.md), are on by default; native `.slean` stores, [spec 038](specs/038-slean-native-format/spec.md), hold a library's modules in one file, filled into a region cache once.)
2. **Engine** *(in progress: [INCREMENTAL.md](INCREMENTAL.md), [spec 030](specs/030-incremental-build/spec.md))*. A resident server keeps libraries loaded and caches warm across files, the command line, the editor and CI. Every step is a memoized query. No proof is ever searched for twice: the statement's hash plus the facts the search read map to a checked certificate, shared like a build cache.
3. **Scheduling** *(planned)*. Dependents need only statements, so proofs become independent jobs across cores and machines. The critical path shrinks to a chain of statements plus the longest single proof.
4. **Elaborator.** Data-oriented:
   - Traversals respect sharing. Three exponential blowups found in one day all came from walking a shared term once per path.
   - Stuck problems wake only when a variable they wait on gets assigned. One file repeated the same type class query 292,000 times.
   - Caches keyed by term ids persist across declarations.
5. **Compiled knowledge.** Library tactics run as native code (Cranelift JIT/AOT, [spec 015](specs/015-interpreter-jit-aot/spec.md)). *Planned:* type class resolution compiled per library version, the way Prolog's WAM compiles resolution, with the same answers in the same order, and simp sets as generated matching code.
6. **Kernel.** Fast and separate, sharing the term store, checking declarations in parallel. Exports are cross-checked by independent kernels.

## Possible language changes

These would change results compared with Lean, so none of them is a default. Each could become an opt-in mode once the oracle measures its cost on Lean's tests, lean-bench and Mathlib:
- a canonical module order that doesn't depend on how imports are written, so tie-breaks agree everywhere and cached lookups are shared more widely, plus a lint for real ambiguities
- limits counted in logical steps instead of allocations
- the module system made mandatory: meta vs runtime phases, public vs private parts
- statements that never depend on proofs, and pure elaboration where any I/O is declared

## Status

1. **Faithful port of the whole implementation** *(done)*. Lean's runtime, kernel, frontend, tactics, compiler and Lake in Rust, ported module by module behind the same symbols and checked against Lean at every step ([PORTING.md](PORTING.md)), matching Lean's output and heartbeats. `Init`, `Std` and user code stay Lean. Alongside it: a fast standalone kernel and an olean reader.
2. **Knowledge database and heap images** for near-free imports, plus native library tactics *(heap images and native library tactics ship; the database import path is opt-in)*.
3. **Build server,** statements-first scheduling and the proof cache *(in progress)*.
4. **Rust elaborator core** behind Lean's API: whnf, definitional equality, instantiation, type classes, discrimination trees, simp *(in progress: [ELABORATOR.md](ELABORATOR.md))*.

The roadmap and the tracks that own each crate are in [PLAN.md](PLAN.md).
