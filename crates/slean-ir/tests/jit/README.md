# slean-ir's own run tests

Tests in the format of Lean's `tests/compile` (a program with a `main`, its expected output in
`X.lean.out.expected`, settings in `X.lean.init.sh`), for behavior Lean's tests don't cover, run
by `tests/compile_pile.rs` with the interpreter, with `--jit` and with `--aot`. Expected outputs
are `lean --run X.lean` of Lean v4.36.0 (stdout and stderr together). A test with an
`X.lean.no_aot` file is not run with `--aot`.

- `extern_error.lean`: an interpreter error (an `extern` without implementation) raised under
  compiled code unwinds through it, and output printed before the error comes first.
- `unknown_decl.lean`: a call of a declaration that has no IR raises the interpreter's "unknown
  declaration" error when it runs, here through a closure called by native code (`List.map`).

Neither runs with `--aot` here: object code raises the interpreter's error (`slean_ir_throw`),
which then unwinds through the C++ frames of the reference toolchain's `libleanshared.so`
(`lean_obj_once_cold`, initializing `main`'s closed terms), whose statically linked C++ runtime
and unwinder do not work with the process's (libgcc's). slean links one C++ runtime.
