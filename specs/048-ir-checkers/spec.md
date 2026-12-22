**ID**: `048-ir-checkers` · **Created**: 2026-12-22 · **Status**: Draft · **Decider**: vjeux · **Owner**: alloc-proof · **Builds on**: spec 006, spec 015, spec 046

# Checking what the compiler produced

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean-ir's passes have turned right programs into wrong ones, silently. The proofs in `proofs/` are about models written by hand, which nothing ties to the Rust. This spec checks the output instead: slean writes the IR it lowers, and a program in Lean decides, function by function, whether its reference counting is right. The checker runs in tests only, never in a user's build.

What it does not see: Cranelift and the lowering to it, the ranges of numbers (spec 047), the runtime, memory order, stack overflow, time and memory. It takes on trust that an `extern` respects the ownership it declares, and that the stock IR given to slean is right.

## Terms

- **Dump**: one line per function: its final IR and what its lowering did besides (FR1).
- **Ownership checker**: `proofs/ir-ownership/IrOwnership.lean`.

## Requirements

- **FR1 — The IR as lowered is written out.** With `SLEAN_LOG=ir-dump=<file>`, slean-ir MUST write each function it compiles, on every path (executable, library, just in time), from the data its code generator lowers: the body, the signatures of its callees, the constructors kept in its stack frame, the calls lowered to a jump that ends the frame, and the constructors it returns in registers. A lowering that leaves out a count the body has MUST be written down too, on its instruction.
- **FR2 — An ownership checker reads it.** The checker MUST print a dump back byte for byte, and answer, for each function, `yes`, `no` with the instruction, or `unsupported`, which is never counted as `yes`. `yes` means that on every path the function releases only references it holds, reads only live objects and fields they have, and changes only an object nobody else can see. The checker is not proved: until it is, a `yes` is evidence, not a proof, and its output says so.
- **FR3 — Every cycle runs it.** `cargo xtask oracle ir-ownership` MUST build the checker with stock Lean of this branch's release, never with slean, and run it on `Init` on the three paths and on the IR of known bugs. It MUST fail when a known bug is accepted, when a function it does not expect is refused or an expected one no longer is, when anything is unsupported, and when nothing was checked.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle ir-ownership` (a path that writes nothing fails) | every cycle |
| FR2 | `oracle ir-ownership`: the IR of five known bugs, and of one written by hand, refused, the IR of the same programs with the fix accepted; a line not printed back the same fails | every cycle |
| FR3 | `a_run_that_checked_nothing_fails`, `a_new_refusal_and_a_missing_one_both_fail`, `a_slean_toolchain_does_not_build_the_checker` (xtask); `oracle ir-ownership` | unit, every cycle |

## Decision log

### DEC-1 — A checker of the output, not a proof of the passes

Each pass is thousands of lines that change often, and the bugs were in the code, not in the idea. A checker is one program, proved once, and it runs on what was really produced. Dec 22 2026.

### DEC-2 — Run first, prove second

An unproved checker already refuses the five known bugs and accepts `Init` but for three functions, stock Lean's own; a proof of a checker that refuses real code would be wasted. Dec 22 2026.

### DEC-3 — Four of the five known bugs are refused at the fault, the fifth is only refused

The fifth was a flag of the whole module: the program was taken to have one thread, and its lowering skipped counts the IR has. The checker refuses every function of such a module that counts references, and points at no instruction. The flag is gone (spec 015 FR70), and the same program compiled without it is accepted. Dec 22 2026.

## Open questions

- **OQ1 — Signatures across modules.** A caller's idea of another module's function is not compared with that module's own.
- **OQ2 — Values.** Whether a pass keeps what a function computes needs a second checker.
