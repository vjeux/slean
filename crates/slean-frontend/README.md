# slean-frontend

Lean's own frontend and standard library, running on slean.

Lean v4.36.0's frontend is Lean code. Lean's compiler turns it into C, one file per module. slean compiles that C against slean's `lean.h` and links it into the `slean` binary. Lean's C++ parts come along for now: the runtime (`libleanrt.a`), the kernel and library (`libleancpp.a`), the command-line driver (`libleanshell.a`) and CaDiCaL. They are replaced function by function with Rust from the runtime, kernel, IR, olean/db and frontend tracks. [EXTERNS.md](EXTERNS.md) lists every C/C++ function the Lean code relies on and the track that replaces each one.

## Building `slean` with the frontend

```
elan toolchain install leanprover/lean4:v4.36.0   # the Lean release slean builds from
cargo xtask slean                                  # target/release/slean and target/slean-toolchain
```

There is no Lean build (spec 004 FR30). `cargo xtask slean` builds the Rust crates, compiles Init and Std from the release's IR with slean's AOT backend (the cold tail, spec 002 FR30: zero C; `--c-init-std` compiles the C the release's `lean --c` generates instead), links the multi-call binary, and assembles `target/slean-toolchain`, a Lean toolchain directory whose `bin/lean` is `slean` and whose other executables (`lake`, `clang`, `cadical`, ...) and `lib`/`include` come from elan's v4.36.0 release. Register it with the command `cargo xtask slean` prints:

```
elan toolchain link slean target/slean-toolchain
lean +slean File.lean      # or: lake +slean build
```

Run directly, `target/release/slean` looks for the standard library next to itself. Point it at one with `LEAN_PATH`, for example `LEAN_PATH=~/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean`.

Without `SLEAN_INTERNAL_LINK_ARGS` (set by `cargo xtask slean`), `cargo build` produces a `slean` without the frontend, which keeps CI fast.

## Replacing Lean's C++ with Rust

A function exported under a C symbol (export!'s native form, or `#[unsafe(no_mangle)]` in tier 1) in any workspace crate that `slean-cli` depends on replaces Lean's C/C++ definition of the same symbol. `cargo xtask slean` finds these functions by scanning the crates' sources. It copies Lean's archives to `target/slean/cpp` with each replaced definition renamed out of the way (`slean_cpp_<symbol>`). The scan does not evaluate `cfg`, so never gate such a function behind a feature: turn a replacement on or off with the dependency edge. A change is held to stock Lean's outcomes by the oracle (spec 013 FR8 for the kernel).

- `cargo xtask cpp-usage [--symbols]` lists the C/C++ object files slean still needs and the symbols it references in each. This is the work list.

The ports are faithful to Lean's allocation and reference-counting behavior, which decides what Lean caches and what it counts as heartbeats. The expression utilities live in [slean-leanobj](../slean-leanobj), shared with the kernel port. `src/cpp` holds their C exports and the frontend's own ports: `instantiateMVars`, dynamic libraries, build configuration.

## Validating

```
cargo xtask oracle lean-tests --slean $PWD/target/release/slean  # Lean's own test suite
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
