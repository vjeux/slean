# slean-frontend

Lean's own frontend and standard library, running on slean.

Lean v4.36.0's frontend is Lean code. Lean's compiler turns it into C, one file per module. slean compiles that C against slean's `lean.h` and links it into the `slean` binary. Lean's C++ parts come along for now: the runtime (`libleanrt.a`), the kernel and library (`libleancpp.a`), the command-line driver (`libleanshell.a`) and CaDiCaL. They are replaced function by function with Rust from the runtime, kernel, IR, olean/db and frontend tracks. [EXTERNS.md](EXTERNS.md) lists every C/C++ function the Lean code relies on and the track that replaces each one.

## Building `slean` with the frontend

```
https_proxy=... cargo xtask lean-deps   # GMP and libuv, built with clang into target/lean-deps
cargo xtask lean-build                  # Lean v4.36.0, cloned to target/lean4, built with clang
cargo xtask slean                       # target/release/slean and target/slean-toolchain
```

From a clean clone this takes about 9 minutes on 40 cores. Only `lean-deps` needs the internet.

`cargo xtask slean` does three things. It compiles the generated C of `Init`, `Std`, `Lean`, `LeanExport` and `Lake` (from `target/lean4/build/release/stage1/lib/temp`) against `crates/slean-rt/include/lean/lean.h`, with the flags Lean's build uses plus `-DLEAN_EXPORTING`. Later runs recompile only changed files. It then links `slean` with `Init`, `Std` and `Lean`, which is the code of Lean's `lean` executable. `Lake` and `LeanExport` are built but not linked: Lean keeps them in `libLake_shared`, which `lean` loads only for plugins that need it. Finally it assembles `target/slean-toolchain`, a Lean toolchain directory. Its `bin/lean` is a copy of `slean`; the other executables (`lake`, `clang`, `cadical`, ...) and `lib`/`include` come from elan's official v4.36.0 release, or from the Lean build if elan doesn't have it. Register it with the command `cargo xtask slean` prints:

```
elan toolchain link slean target/slean-toolchain
lean +slean File.lean      # or: lake +slean build
```

Run directly, `target/release/slean` looks for the standard library next to itself. Point it at one with `LEAN_PATH`, for example `LEAN_PATH=~/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean`.

Without `SLEAN_LINK_ARGS` (set by `cargo xtask slean`), `cargo build` produces a `slean` without the frontend, which keeps CI fast.

## Replacing Lean's C++ with Rust

A function marked `#[unsafe(no_mangle)]` (or `export_name`) in any workspace crate that `slean-cli` depends on replaces Lean's C/C++ definition of the same symbol. `cargo xtask slean` finds these functions by scanning the crates' sources. It copies Lean's archives to `target/slean/cpp` with each replaced definition renamed to `slean_cpp_<symbol>`, and keeps those originals linked. The scan does not evaluate `cfg`, so never gate such a function behind a feature: turn a replacement on or off with the dependency edge.

- `SLEAN_CROSSCHECK=1` cross-checks each wrapped function against its C++ original on every call ([`slean_leanobj::crosscheck`](../slean-leanobj/src/crosscheck.rs)). The C++ runs twice (a warm-up, then the compared run), then the Rust port runs. Any difference aborts: in the result's structure, scalars and sharing, or in the number of Lean objects allocated, which `maxHeartbeats` counts. Results that update large shared objects, like a metavariable context, are compared by their differences from the input.
- `cargo xtask cpp-usage [--symbols]` lists the C/C++ object files slean still needs and the symbols it references in each. This is the work list.

The ports are faithful to Lean's allocation and reference-counting behavior, which decides what Lean caches and what it counts as heartbeats. The expression utilities live in [slean-leanobj](../slean-leanobj), shared with the kernel port. `src/cpp` holds their C exports and the frontend's own ports: `instantiateMVars`, dynamic libraries, build configuration.

## Validating

```
cargo xtask oracle lean-tests --slean $PWD/target/release/slean                     # Lean's own test suite
SLEAN_CROSSCHECK=1 cargo xtask oracle lean-tests --slean $PWD/target/release/slean  # same, cross-checked
```

## Regenerating EXTERNS.md

```
cargo xtask externs --lean-src <lean4 checkout>
```

The inventory comes from three sources:
- the `@[extern]` and `@[export]` attributes in Lean's sources;
- the function definitions in Lean's C and C++ sources;
- the symbol tables of the build's static libraries: what the compiled Lean code needs from C/C++, what the C++ code needs from Lean, and what the C++ kernel and library need from the C++ runtime.

To change an owner or a file note, edit `xtask/src/externs.rs`, then regenerate.
