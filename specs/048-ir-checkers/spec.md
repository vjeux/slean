**ID**: `048-ir-checkers` · **Created**: 2026-12-22 · **Status**: Draft · **Decider**: vjeux · **Owner**: alloc-proof · **Builds on**: spec 006, spec 015, spec 046

# Checking what the compiler produced

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean-ir's passes have turned right programs into wrong ones, silently. The proofs in `proofs/` are about models written by hand, which nothing ties to the Rust. This spec checks the output instead: slean writes the IR it lowers, and a program in Lean decides, function by function, whether its reference counting is right. The checkers in Lean run in tests only, never in a user's build. One of them is proved, and slean has it in Rust too: a pass whose output it reads (FR5) is held to it in every build, function by function, and tests hold the Rust to the Lean (FR4).

What it does not see: Cranelift and the lowering to it, the ranges of numbers (spec 047), the runtime, memory order, stack overflow, time and memory. It takes on trust that an `extern` respects the ownership it declares, and that the stock IR given to slean is right.

## Terms

- **Dump**: one line per function: its final IR and what its lowering did besides (FR1).
- **Ownership checker**: `proofs/ir-ownership/IrOwnership.lean`, not proved.
- **The three proved checks**: `proofs/ir-ownership/Own/`, and in Rust `engines/slean-ir/src/opt/own.rs`, `reuse.rs` and `own/same_loops.rs`. The first (`Own.certified`) says that a function counts its references right. The second (`Own.movedB`) says that one function is another with frees moved later, some to a constructor that writes the cell. The third (`Own.sameLoops`) says that one function is another with copies of its loop, each for a state it is entered in.
- **Certificate**: the states the first check found a function's join points entered in. It is what is checked, however it was found.

## Requirements

- **FR1 — The IR as lowered is written out.** With `SLEAN_LOG=ir-dump=<file>`, slean-ir MUST write each function it compiles, on every path (executable, library, just in time), from the data its code generator lowers: the body, the signatures of its callees, the constructors kept in its stack frame, the calls lowered to a jump that ends the frame, and the constructors it returns in registers. A lowering that leaves out a count the body has MUST be written down too, on its instruction.
- **FR2 — An ownership checker reads it.** The checker MUST print a dump back byte for byte, and answer, for each function, `yes`, `no` with the instruction, or `unsupported`, which is never counted as `yes`. `yes` means that on every path the function releases only references it holds, reads only live objects and fields they have, and changes only an object nobody else can see. The checker is not proved: a `yes` is evidence, not a proof, and its output says so.
- **FR3 — Every cycle runs it.** `cargo xtask oracle ir-ownership` MUST build the checker with stock Lean of this branch's release, never with slean, and run it on `Init` on the three paths and on the IR of known bugs. It MUST fail when a known bug is accepted, when a function it does not expect is refused or an expected one no longer is, when anything is unsupported, and when nothing was checked.
- **FR4 — slean's checks are the proved ones.** `proofs/ir-ownership` MUST prove, on Lean's standard axioms alone, that a program of functions the first check accepts never touches an object that is not there, releases one that is not there or changes one that something else holds (`Own.never_bad`); and that where the old code does not go bad, what the new code returns after the second check the old code can return, with the same objects in memory (`Own.same_result`), and it ends when the old code does (`Own.same_length`). The Rust versions MUST give the same verdict, reason and certificate as the Lean ones for every function of `Init` on the three paths, and for copies damaged on purpose of each function FR5 changes; what the proofs say an instruction does MUST be what its machine code does. A function outside the proofs (objects in its frame, results in registers) is skipped, never accepted.
- **FR5 — A new object may be written into a cell the function has emptied.** In an executable, where a function frees a cell and then makes an object of the same layout (as many objects, `USize`s and other bytes), the object MAY be written into the cell instead of a new one. It MUST be the last change to the function's code, made only when both checks accept the result; a function either refuses is compiled as it was, and `SLEAN_LOG=jit` says so. A cell MUST NOT wait across a call whose result is returned at once, nor keep a number of its last object, and a write is charged the heartbeat of the allocation it replaces.
- **FR6 — Every cycle compares them.** `cargo xtask oracle ir-ownership` MUST build the proofs with stock Lean, and fail when one does not hold or rests on another axiom, when the two versions differ on anything FR4 or FR8 names, and when FR5 or FR7 changes fewer functions of `Init` than it did.
- **FR7 — A loop may keep its state in variables.** In an executable, where a function calls itself last with cells that are its own alone, it MAY get a second copy of its loop, for that state. The copy's parameters are the cells and what their fields hold: a field known is not read again, a cell known to be the function's is not asked whether it is shared, counts that cancel are left out, and a store into a cell waits until something else could see it (a call that is given the cell, a return, a store of the cell itself), or is left out when the cell is freed first. A way that leaves the state does the stores that wait and goes on in the function's own code. It MUST NOT make, free or move an object that the old code does not, so memory and heartbeats stay what they were. Such a function MUST call no code but C functions that run none of Lean's and see and change only what they get to from their arguments, a list by name (`runs_alone`, DEC-7), each declared with the types `lean.h` gives it, and itself, last; it applies no closure. It is so on the stack once at a time, and a frame of its that is larger costs that once. What it proposes takes bounded work, whatever the function: one whose cells hold one another too often, or whose state has more than 100 fields, stays as it was. A function the checks refuse is compiled as it was, and `SLEAN_LOG=jit` says so and why; this change comes before FR5's, and nothing changes the code after them.
- **FR8 — The check of a loop is the proved one.** `proofs/ir-ownership` MUST prove, on Lean's standard axioms alone, of a program of functions that the first check accepts, any number of which are replaced as the third check accepts, that whatever a call of any function does in the new program it does in the old one, with the same result and the same objects in memory, in no more calls and jumps than there (`Own.loops_ok`), and that the new program never goes bad (`Own.loops_safe`). The Rust version MUST give the verdict and the reason of the Lean one for every loop of `Init` that FR7 proposes, and for copies damaged on purpose: of the new code, of the old code, and of the state the copy is for. It MAY refuse what the Lean one accepts, only for what that one does not read (which element of an array is read, a type that promises more than is given), and each such kind of damage says so by its name.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle ir-ownership` (a path that writes nothing fails) | the full check |
| FR2 | `oracle ir-ownership`: the IR of five known bugs, and of three made for this (an object changed after its count grew, a cell written that has another layout, one that may be shared), refused, the IR of the same programs with the fix accepted; a line not printed back the same fails | the full check |
| FR4 | `oracle ir-ownership`; slean-ir tests/ownership_reading.rs (each instruction, run on objects whose counts are known, against the proofs' rule of that name); `two_join_points_with_one_number_are_refused` | the full check, unit |
| FR5 | slean-ir `a_free_may_move_past_what_does_not_touch_its_cell`, `a_free_does_not_end_a_tail_call`, `every_jump_comes_with_the_cells_that_wait`, `a_reused_cell_keeps_no_number`, `an_emptied_cell_takes_the_next_object`; tests/exe_object.rs `objects_written_into_freed_cells_run_as_the_c_built_ones` | unit, integration |
| FR6 | `a_difference_from_the_proved_checks_fails` (xtask); `oracle ir-ownership` | unit, the full check |
| FR7 | slean-ir tests/unpacked_loops.rs `unpacked_loops_run_as_the_c_built_ones`, `closures_that_call_unpacked_loops_do_as_the_c_built_ones`, `a_finalizer_that_runs_the_loop_sees_nothing_of_it`, `a_deep_recursion_that_ends_in_an_unpacked_loop_goes_as_deep`; `every_c_function_a_loop_may_call_is_leans`, `an_extern_with_other_types_is_no_c_function_of_leans`, `a_cell_stored_into_itself_ends_the_pass`, `cells_held_twice_by_one_another_end_the_pass`; `xtask oracle` (ir-fuzz's family 23) | integration, unit, fuzz |
| FR8 | `oracle ir-ownership`; slean-ir `a_rule_the_damaged_copies_do_not_need_refuses`, `what_the_proof_does_not_see_is_compared`, `a_copy_of_the_loop_is_given_what_its_parameters_say` | the full check, unit |
| FR3 | `a_run_that_checked_nothing_fails`, `a_new_refusal_and_a_missing_one_both_fail` (xtask); `what_is_not_stock_lean_is_refused` (slean-test-env: a checker that slean compiled would be judged by the compiler it checks); `oracle ir-ownership` | unit, the full check |

## Decision log

### DEC-1 — A checker of the output, not a proof of the passes

Each pass is thousands of lines that change often, and the bugs were in the code, not in the idea. A checker is one program, proved once, and it runs on what was really produced. Dec 22 2026.

### DEC-2 — Run first, prove second

An unproved checker already refuses the five known bugs and accepts `Init` but for three functions, stock Lean's own; a proof of a checker that refuses real code would be wasted. Dec 22 2026.

### DEC-3 — Four of the five known bugs are refused at the fault, the fifth is only refused

The fifth was a flag of the whole module: the program was taken to have one thread, and its lowering skipped counts the IR has. The checker refuses every function of such a module that counts references, and points at no instruction. The flag is gone (spec 015 FR70), and the same program compiled without it is accepted. Dec 22 2026.

### DEC-4 — The pass proposes, proved checks decide

Reuse of cells returns (it was deleted with the analysis it stood on, spec 015) as a pass that uses no fact about another function, and whose every output is checked before it is compiled. A wrong pass costs speed. The checks are Rust, since slean runs no compiled Lean (spec 006 DEC-7), and tests tie them to the proofs. Lean's own compiler reuses cells too, but where a join point's body can take a cell it does not look at the code before the jump, and frees it there. Dec 22 2026.

### DEC-5 — What the proofs assume

That runtime and C functions respect their signatures, end, and do not notice an object they cannot reach; that a value has the type the IR gives it; that the old code, Lean's, does not go bad; that a closure does the same in both programs, also when it is one of a function that was changed (the theorem says so of each call of it, and tests/unpacked_loops.rs tries it). They say nothing of threads, time, memory used, or Cranelift. The step from slean's IR to the proofs' is made twice, once for the dump and once in Rust, and tested, not proved. Dec 22 2026.

### DEC-6 — A loop's old bugs cannot come back

The pass deleted on Dec 21 (spec 015) guessed the shape of a loop's state from how the code used it, and lost fields. Here the state is what the first check, proved, knows at each place where the function calls itself; a field it does not know stays in its cell and is read from there. Unboxed numbers in a cell stay there too. Dec 22 2026.

### DEC-7 — What such a loop may call, and what that leaves open

The C functions of `lean.h` on numbers, arrays, byte arrays and strings, by name. Not on the list are all those that keep something between calls or run code of Lean's: references (`IO.Ref`), tasks and promises, thunks, module initializers, files, processes, the clock and the event loop; those that tell something of an object itself (whether it is shared, its address, `dbgTraceIfShared`), or mark it; and every C function of a user's, of which nothing is known. The function stays as it was where its loop calls one.

What some of them do besides stays where it was: `array_get` and its like print a panic's message (and end the process under `LEAN_ABORT_ON_PANIC`), `nat_pow`, a shift or an array too large end it. That is right only because the checks compare the calls one by one, in their order; no later change of the code may move one across another.

Two things still run other code from inside such a loop: a release that frees an object of C's whose finalizer calls Lean, and a constant that is computed at its first use. Then the function may be on the stack more than once, with a frame that may be larger than before: only a deeper stack, never a wrong answer. A constant is computed once, and a finalizer is a user's C code. Dec 22 2026.

## Open questions

- **OQ1 — Signatures across modules.** A caller's idea of another module's function is not compared with that module's own.
- **OQ2 — Values.** Whether a pass keeps what a function computes needs a checker of its own; the second check of FR4 covers one pass, whose output is its input but for frees, and that of FR8 another, whose output is its input but for a copy of its loop.
