**ID**: `047-typed-native-facts` · **Created**: 2026-12-20 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-meta · **Builds on**: spec 001, spec 015

# Natural numbers in native code

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A natural number in compiled code can be of any size, so the native code for `x + y` tests that both operands are small, adds, tests for overflow, and keeps a big-number fallback. slean's own native backends (the JIT and object code, spec 015) leave a test out where the code in front of it says enough: a factor or a divisor is a literal, a number was boxed by this very code, or spec 015 FR46's version knows it small. No range of a number is worked out (DEC-4).

They do not use what types say (`Fin 256`, `BitVec 16`, `{ x : Nat // x < 1000 }`): such a bound is only as true as the program's proofs (FR1, DEC-3).

Nothing Lean code can see changes: the IR, the `.olean` files and LCNF stay byte for byte Lean's (spec 001 FR3), and every result stays what the interpreter gives (spec 015 FR1).

## Terms

- **Small number**: a natural number at most `LEAN_MAX_SMALL_NAT` (2^63 - 1 on a 64-bit platform). Lean keeps every such number a tagged scalar and every larger one a big-number object.

## Requirements

- **FR1 — Only the code bounds a number.** Compiled code MUST NOT use a bound that a type gives a number: not `Fin n`'s, `BitVec w`'s, a subtype's, nor that of a character's code point (`Char.toNat` is a 32-bit number). Such a bound rests on every proof in the program (`⟨x, sorry⟩ : Fin 10` compiles), and on reading the type right: a constant of the user's named `«LT.lt»` read as `LT.lt`, and a helper of the compiler's taken for the constant of its name, each made `native_decide` prove `False`. A program that gives a number past its type's bound MUST compute what stock Lean's does. And what a function called does MUST be known by the C function its declaration says it is (`@[extern "lean_nat_mod"]`, `Callable::c_symbol`), never by its name, for its result's range as for anything else the native backends know of a callee: a file that does not import the module of Lean's with `Nat.xor` or `Int.ofNat` may declare its own, which also proved `False`.
- **FR3 — Fewer tests on numbers known small.** The inline lowering of `lean_nat_sub`, `lean_nat_mul`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le` MUST omit the test that both operands are scalars when both are known small, and MUST divide by a divisor the IR defines as a nonzero literal without the zero test (by a power of two: a shift, or a mask), whatever the number divided. The inline array primitives (`lean_array_get`, `lean_array_get_borrowed`, `lean_array_set`, `lean_array_swap`, `lean_byte_array_get`) MUST leave out the tag test of an index known small, keeping their bounds test. Known small is a literal below 2^62 that the IR defines, and what spec 015 FR46 knows where the code runs. Nothing else is.
- **FR4 — A second line of defense.** *(review)* Code FR3 compiles without a tag test MUST produce only scalars all the same, so that a number wrongly known small would give a wrong number, never a pointer or a freed object.
- **FR5 — Division by zero stays defined.** A divisor that is no literal MUST keep the zero test (branch-free), so that `x / 0 = 0` and `x % 0 = x` hold.
- **FR13 — A multiplication by a literal has no high half.** Compiled code multiplying a natural number by a literal k of at least 2 MUST test the other factor against `MAX_SMALL / k` (the product is small exactly then) and multiply, not compute the product's high half to detect the overflow (`mulx` or `mul`, then two tests).
- **FR14 — An addition branches on its carry.** Compiled code adding two natural numbers MUST test the operands' tags, then branch on the carry of the `add` itself (Cranelift folds a branch on `uadd_overflow`'s flag into the jump), not combine the carry with the tag test into one condition, which materializes it (`setb`, `movzx`, `cmp`).
- **FR15 — A number known small is boxed as it is.** Compiled code converting a machine word to a natural number (`USize.toNat`, `UInt64.toNat`) MUST box it without testing its top bit when the instructions making it show the bit clear: a non-negative constant, a mask with such a value (`h &&& 31`), a right shift by a constant amount of at least one, a zero extension. (`PersistentHashMap.insertAux` tested its slot `(mod2Shift h shift).toNat`, then masked it again to box it.)
- **FR16 — Numbers boxed by the code compare as numbers.** Compiled code MUST treat as a scalar a natural number it boxed itself from a machine word (FR15's, an array's size): an operation on two such operands takes no tag test (FR3's fast path alone), and a comparison of two compares the words themselves, with no box made for it, its result branched on as the comparison sets the flags (an array size boxed only to be compared, `j < es.size` in `Array.modify`; a result merged from a fast and a slow path is materialized: `setb`, `test`).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | tests/lean/adversarial/ir/bounds_of_types.lean and tests/lean/adversarial/ir/false_proofs.lean (numbers past the bound of `Fin`, `BitVec`, subtypes and `Char`, structures and vectors with false proofs, and relations that read like Lean's; interpreted, compiled just in time and as executables: stock Lean's output), tests/lean/adversarial/ir/names_of_helpers.lean; tests/soundness/packages/names_with_a_dot and tests/soundness/packages/own_names (from a library `lean` loads, and compiled just in time); slean-ir `a_number_typed_tagged_may_be_a_big_one`, `a_loop_over_small_numbers_takes_a_big_one`, `a_for_loop_over_a_range_gives_leans_sums`; `xtask oracle ir-fuzz` (its family of numbers behind such types) | integration, fuzz |
| FR3 | slean-ir `a_literal_divides_any_number` (nine literals, each number around them, around the largest small number and past it: Lean's quotients and remainders), `array_reads_at_known_small_indices_keep_their_bounds_test`; tests/lean/adversarial/ir/nat_boundaries.lean, tests/lean/adversarial/ir/nat_loop_versions.lean; `oracle lean-tests` (the JIT on) | integration |
| FR5 | slean-ir `a_divisor_that_is_no_literal_keeps_its_zero_test` | integration |
| FR13 | slean-ir `a_multiplication_by_a_literal_has_no_high_half` (no `mul r/m64` or `mulx` in `x * 3`'s code; red with the high-half test), `multiplication_by_a_literal_and_addition_are_exact_at_the_bound` (`MAX_SMALL / 3` times 3 a scalar, one more the big number, a big number times 3 the big product) | integration |
| FR14 | slean-ir `an_addition_branches_on_its_carry` (no `setb` in an addition of natural numbers' code; red with the combined condition), `multiplication_by_a_literal_and_addition_are_exact_at_the_bound` (`MAX_SMALL + 1` is the big number `2^63`) | integration |
| FR15 | slean-ir `a_masked_index_is_small_and_compared_with_a_size_as_numbers` (no call of `lean_big_usize_to_nat` in the code of `(h &&& 31).toNat`; red with the top-bit test) | integration |
| FR16 | slean-ir `a_masked_index_is_small_and_compared_with_a_size_as_numbers` (no `setb` in the comparison of that slot with an array's size; red with the boxed operands compared) | integration |

## Decision log

### DEC-1 — Facts for the native backends, not typed LCNF

vjeux green-lit "Typed LCNF before proof erasure" on Dec 20 2026 (08:24 PT, through the coordinator: "Do all of that"): `Fin 256` as a byte, subtypes without overflow or zero tests, fixed-size vectors, typeclass specialization and purity facts for the native backends. Two facts shape where it lives. Spec 001 FR3 holds the compiler's saved output (`baseExt`, `monoExt`, `impureSigExt`, the IR) to the reference's, so LCNF's types and the IR cannot carry new information; and spec 015 makes the JIT a speed option that never changes what a program prints. LCNF's types also no longer have the bounds (`toLCNFType` erases value arguments), so they come from the kernel types, which the `.olean` files and the environment keep. The facts are therefore side data the native backends compute when they compile, keyed by declaration (`JitEnv::facts`), with nothing saved. Rejected: keeping bounds in LCNF types (changes the saved LCNF and the IR, spec 001 FR3); a sidecar file written at elaboration (a new format to keep in step with the IR, for data the `.olean` already holds). Dec 20 2026.

### DEC-2 — Types bound the overflow tests, never memory safety or division

Bounds from types are only as true as the program's proofs, and Lean compiles code whose proofs are `sorry`. Code compiled with them therefore keeps every result a scalar (FR4: the `| 1` that turns a pointer into a wrong number costs one instruction and is a no-op on a true scalar) and keeps the zero test of a divisor only a type says is nonzero (FR5: two branch-free instructions, beside a division of tens of cycles). Under a false proof a program may then compute a different number than stock Lean, which DIFFERENCES.md records; it never crashes or corrupts memory. Rejected: trusting types for everything (a false proof would turn a big number's pointer into arithmetic on its address, and a division by zero into a trap); trusting them for nothing (no gain for the parameters of a function typed `Fin 256`). Dec 20 2026.

### DEC-3 — Bounds from types are gone

DEC-1's facts from kernel types, and with them DEC-2, no longer hold: compiled code used `Fin n`, `BitVec w` and subtype bounds from Dec 20 to Dec 22 2026. **They were wrong for users:** a program with a `sorry` printed another number than stock Lean's (DIFFERENCES.md had it), and three times a type was read for another than it was, which made `native_decide` prove `False`. **They gained nothing measurable:** with one switch that ignored them, 0 of the 1,167 object files of `Init` and `Std` compiled as executables changed, 0 of Lean's 22 compile benchmarks' programs, and `lean` took the same time on 40 test files (79.0 and 78.9 s of CPU); a loop written to show them off ran 12% faster. Rejected: reading types more carefully (every proof in the program would still have to be true); a bound checked on entry (the test it saves). Ranges worked out from the code stay: they trust neither. (Not for long: DEC-4.) Dec 22 2026.

### DEC-4 — Ranges worked out from the code are gone

From Dec 20 to Dec 23 2026 compiled code worked out the range of each number of a function: over its IR, over its join points and loops (widened after three rounds), from the comparisons before it; and it compiled a loop twice, with a guard at its start that chose the copy for small numbers. **Four times that was wrong:** a guard held for a field that the loop writes; a value that a type calls `tagged` was taken for a small one; a guard read a field in front of a call that ends the program for an object without that field, and `lean` ended with a segmentation fault; and a range found for one variable was taken for another's, where a metaprogram gave both one number. **It gained nothing where it counts:** a build of Mathlib took 43,021 s of processor time with it and 43,134 s without (two rounds each, 192 processors). Nine programs of lean-bench are slower than stock Lean's. Seven of them ran as many instructions without it (within 0.2%), `iterators` 5.6% and `treemap` 3.7% more, in as many cycles (within 1%; `select` 3% more, whose hot code is the runtime's and the same in both). It was good for loops of plain arithmetic: one of `(x * 1103515245 + 12345) % 2^31` alone takes 3.06 G cycles without it, 2.73 G with it (stock Lean 2.63 G), and `io_compute` runs 17% more instructions in as many cycles. Rejected: a repair of each case (the analysis had no counterpart in Lean to hold it against, and each mistake was found by reading). It could come back proved, or with each range asked at run time. vjeux's rule of Dec 22 ("if it's not correct we shouldn't have it"), decided by the coordinator, Dec 23 2026.

## Open questions

None.
