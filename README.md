# slean

A fast implementation of [Lean 4](https://github.com/leanprover/lean4) in Rust, built to be compatible with the latest Lean release (currently v4.36.0).

**Status: started in December 2026. Nothing works yet, and anything can change at any time.**

## Why

Profiling real Lean projects shows that most build time goes to work that does not need to happen, and that every part of the pipeline has a lot of slack.

| Where the time goes in a 38,409-file formalization (85 CPU-hours) | Share |
|---|--:|
| Importing: mapping .olean files and rebuilding indexes, in every process | 42% |
| Type class resolution | 19.5% |
| Tactics | 11.5% |
| Writing .olean files | 8.5% |
| Interpreting library tactics | 6.6% |

- Independent kernels check the same proofs with 6–9% of the official kernel's instructions, and a `decide`-heavy proof goes from 19 minutes to 21 seconds ([kernel table](https://github.com/vjeux/lean-bench#kernel-checkers-every-independent-lean-kernel-on-the-benchmark-exports)).
- A single day of profiling found three exponential traversals and one file repeating the same type class query 292,000 times.
- Builds wait on whole files: a 40-core build kept 30 cores busy on average and waited 36 minutes on one file.

## Design

See [ARCHITECTURE.md](ARCHITECTURE.md). In short:
- one interned knowledge database instead of loading .olean files in every process
- a resident build server with query-level incremental compilation and a shared proof cache
- statements-first scheduling across cores and machines
- data-oriented elaboration and compiled library knowledge
- a fast kernel, cross-checked by independent kernels

Compatibility comes first: the reference Lean release is the oracle for every change.

## Plan

See [PLAN.md](PLAN.md). Contributor rules are in [AGENTS.md](AGENTS.md).

## Benchmarks

Speed is measured with [lean-bench](https://github.com/vjeux/lean-bench).

## License

Apache 2.0, like Lean 4. Parts of slean are ports of Lean 4 code (Copyright Microsoft Corporation and the Lean FRO contributors); see [NOTICE](NOTICE).
