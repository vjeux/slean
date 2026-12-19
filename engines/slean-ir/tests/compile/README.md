# Interpreter tests from Lean

These programs and their expected outputs are copied unchanged from Lean v4.36.0's
`tests/compile` (https://github.com/leanprover/lean4, Apache License 2.0, Copyright Microsoft
Corporation and the Lean FRO contributors; see `NOTICE` at the repository root).

`tests/compile_pile.rs` runs them the way Lean's suite runs the interpreted half of the pile
(`lean --run`), with slean-ir's interpreter. `cargo xtask ir-tests --lean-src <lean4 checkout>`
runs the whole pile.
