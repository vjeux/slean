# LeanExt (experimental)

This directory is an experiment, not part of the slean toolchain. It proposes a
small runtime compiler API in the `Lean.Runtime` namespace for software that
ships a limited Lean JIT compiler with each installation instead of requiring a
full ahead-of-time toolchain.

`Lean.Runtime.compile` takes a `Lean.Syntax` term, elaborates it at a type known
at first-stage compile time (`TypeExpr`), compiles it through
`Lean.Meta.evalExpr`, and returns the value at that type. The generated
definition is interpreted until slean's JIT threshold; with
`SLEAN_TUNE=jit-threshold=1` the next call runs native code. The expected type
expression and the result type come from the same `α`, so an ill-typed syntax
is rejected before compilation.

It is experimental. It relies on `Lean.Meta.evalExpr`, `unsafe` APIs and slean's
JIT, and is not proposed for the Lean core or the toolchain. It is useful when a
program wants to embed a small Lean runtime compiler and keep the runtime and
the code it generates in the same process.
