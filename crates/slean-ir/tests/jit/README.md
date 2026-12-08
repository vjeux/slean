# slean-ir's own run tests

Tests in the format of Lean's `tests/compile` (a program with a `main`, its expected output in
`X.lean.out.expected`, settings in `X.lean.init.sh`), for behavior Lean's tests don't cover, run
by `tests/compile_pile.rs` with the interpreter and with `--jit`. Expected outputs are
`lean --run X.lean` of Lean v4.36.0 (stdout and stderr together).

- `extern_error.lean`: an interpreter error (an `extern` without implementation) raised under
  compiled code unwinds through it, and output printed before the error comes first.
