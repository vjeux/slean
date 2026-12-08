# slean-frontend

Lean's own frontend, standard library and Lake, running on slean.

Lean v4.36.0's frontend is Lean code. Lean's compiler turns it into C, one file per module. slean compiles that C against slean's `lean.h` and links it into the `slean` binary. Lean's C++ parts come along for now: the runtime (`libleanrt.a`), the kernel and library (`libleancpp.a`), and the command-line driver (`libleanshell.a`). They are replaced piece by piece with Rust from the runtime, kernel, IR, olean/db and frontend tracks. [EXTERNS.md](EXTERNS.md) lists every C/C++ function the Lean code relies on and the track that replaces each one.

## Building `slean` with the frontend

You need a clang build of Lean v4.36.0. It provides the generated C (`build/release/stage1/lib/temp/**/*.c`) and the C++ libraries:

```
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover/lean4
cd lean4 && cmake --preset release -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ && make -j"$(nproc)" -C build/release
```

Then, from the slean checkout:

```
cargo xtask stdlib --lean-build <lean4>/build/release/stage1
SLEAN_LINK_ARGS=$PWD/target/slean/link-args.txt cargo build --release -p slean-cli
```

`cargo xtask stdlib` compiles the generated C for `Init`, `Std`, `Lean`, `LeanExport` and `Lake` against `crates/slean-rt/include/lean/lean.h`. It uses the flags Lean's build uses, plus `-DLEAN_EXPORTING`. On 40 cores this takes about 30 seconds, and later runs recompile only changed files. It writes one static library per package to `target/slean/lib`, and the link arguments to `target/slean/link-args.txt`. Without `SLEAN_LINK_ARGS`, `cargo build` produces a `slean` without the frontend, which keeps CI fast.

`slean` accepts `lean`'s command line. It finds the standard library's `.olean` files through `LEAN_PATH`, for example a v4.36.0 toolchain's `lib/lean`:

```
LEAN_PATH=~/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean target/release/slean File.lean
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
