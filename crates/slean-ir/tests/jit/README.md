# slean-ir's own run tests

Tests in the format of Lean's `tests/compile` (a program with a `main`, its expected output in
`X.lean.out.expected`, settings in `X.lean.init.sh`), for behavior Lean's tests don't cover, run
by `tests/compile_pile.rs` with the interpreter, with `--jit` and with `--aot`. Expected outputs
are `lean --run X.lean` of Lean v4.36.0 (stdout and stderr together). A test with an
`X.lean.no_aot` file is not run with `--aot`.

- `extern_error.lean`: an interpreter error (an `extern` without implementation) raised under
  compiled code unwinds through it, and output printed before the error comes first. Not with
  `--aot`: object code cannot raise interpreter errors, and calls such an `extern` through
  `lean_internal_panic` (Lean's C backend would not link).
