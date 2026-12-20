**ID**: `047-typed-native-facts` · **Created**: 2026-12-20 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-meta · **Builds on**: spec 001, spec 015

# Typed facts for native code

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's compiler forgets what types say about values. `Fin 256` is a natural number below 256, but by the time the compiler represents it (LCNF's `toLCNFType` turns every value argument of a type into `lcAny`, so `Fin 256` is `Fin lcAny`, and the IR's `tobj`) it is a number of any size, and the native code for `x + y` tests that both operands are small, adds, tests for overflow, and keeps a big-number fallback. slean's own native backends (the JIT and the AOT, spec 015) read those facts back: from the kernel types of the declarations being compiled and called, and from the IR's own arithmetic (`x % 256` is below 256 whatever `x` is). Natural number primitives on numbers known to be small are then compiled without the tests a number of unknown size needs.

Nothing Lean code can see changes: the IR, the `.olean` files and LCNF stay byte for byte Lean's (spec 001 FR3), and every result stays what the interpreter gives (spec 015 FR1). The facts are side data of the native backends only (DEC-1).

## Terms

- **Small number**: a natural number at most `LEAN_MAX_SMALL_NAT` (2^63 - 1 on a 64-bit platform). Lean keeps every such number a tagged scalar and every larger one a big-number object.
- **Facts** of an IR declaration: for each parameter and for the result, what its kernel type says of the value (`slean_ir::facts::DeclFacts`): nothing, a range, below another parameter's value (`Fin n`), or below 2 to the power of another parameter's value (`BitVec w`).
- **Range** of a variable: the interval its natural number values lie in, computed over a function's IR (`slean_ir::facts::FnRanges`).

## Requirements

- **FR1 — Facts from kernel types.** The native backends MUST take an IR declaration's facts from the kernel type of the constant of the same name, when the type has at least as many leading binders as the declaration has parameters (the IR's parameters are then its binders, one by one): `Fin c` and `Fin n` (below the literal `c`, or below parameter `n`'s value), `BitVec c` and `BitVec w` (below `2^c`, or `2^w`), and `{ x : Nat // p }` for a predicate `p` made of `x < c`, `x ≤ c`, `c < x`, `x > c`, `x ≥ c`, `c ≤ x`, `x ≠ 0` and `∧`, each `c` a literal (raw, or `OfNat.ofNat Nat c _` as numerals elaborate). Object code (AOT) reads the type from the declaring module's `.olean` or from the pack holding the module (slean-ir's `FileEnv`: a package pack's INDEX, or a module pack's constants by their names' hashes), code compiled just in time from the kernel environment (`kernel_find?`). A declaration without such a constant (the compiler's auxiliary declarations) has no facts.
- **FR2 — Ranges from the IR.** The ranges of a function's natural numbers MUST be computed forward over its IR, as the native backends compile it (after spec 015 FR23's inlining): a literal is itself; `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.log2` and `Nat.gcd` give the range their semantics give their operands' ranges (`x / 0 = 0`, `x % 0 = x`); `UInt8.toNat` to `UInt64.toNat`, `USize.toNat` and `Char.toNat` are below their type's bound; `Array.size`, `ByteArray.size`, `FloatArray.size`, `String.length` and `String.utf8ByteSize` are small (an object's size fits in memory); a call's result takes its callee's FR1 result fact, given its arguments' ranges; a variable the IR types `tagged` is a scalar; a parameter takes its declaration's FR1 fact; and a join point parameter takes the hull of the arguments of every jump to it, widened to any value once it grew three times (a loop counter).
- **FR3 — Fewer tests on small numbers.** The inline lowering of `lean_nat_add`, `lean_nat_sub`, `lean_nat_mul`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le` MUST omit the test that both operands are scalars when both are known small; MUST add two such numbers as tagged values (`box(x) + box(y) - 1`), and multiply them, without the overflow test when the result is known small; MUST subtract without the test of a negative difference when the first is known at least the second; and MUST divide by a divisor the IR defines as a nonzero literal without the zero test (by a power of two: a shift, or a mask).
- **FR4 — A false proof never makes code unsafe.** The bounds FR1 reads hold in every program whose proofs are true. Code FR3 compiles without a tag test MUST produce only scalars, so that a value a false proof (`sorry`, an unsafe cast) lets exceed its type's bound gives a wrong number (DIFFERENCES.md), never a pointer, a freed object or a crash.
- **FR5 — Division by zero stays defined.** A divisor that only a type says is nonzero MUST keep the zero test (branch-free), so that `x / 0 = 0` and `x % 0 = x` hold even under a false proof.
- **FR6 — Object code is rebuilt when facts change.** An AOT object MUST count as stale once the facts of any declaration its compilation read change, its own module's declarations included: a type's bound can change while the IR stays the same.
- **FR7 — Loops run a copy that knows their ranges.** A function whose IR makes self tail calls (compiled as jumps back to its start: a loop) MUST, when the ranges its parameters keep around the loop (the least ranges containing every self tail call's arguments whenever the parameters are in them, widened) keep some parameter small and let more `Nat` primitives skip the tag test than its plain compilation does, and when it has at most 256 IR instructions, be compiled twice: a copy compiled with those ranges, whose self tail calls jump to its own start, and the plain copy, whose self tail calls jump back to a guard at the function's start that sends a run to the copy whose ranges its parameters are in (each guarded parameter a scalar in its range). A run entering with parameters out of range (a big number, or a bound a false proof broke) runs the plain copy. Both copies count their runs as the loop's (spec 015 FR12).
- **FR8 — Arrays name their elements' type.** A declaration's facts MUST also give, for each parameter and for the result whose kernel type is `Array S` with `S` an application of a constant, that constant (`DeclFacts::param_elem`, `DeclFacts::ret_elem`), so that a native layout depending on the elements' type (a flat array of structures) can rely on it at a declaration's boundary: kernel types guarantee every element is an `S`.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | slean-ir `facts::kernel_type_tests::fin_and_bitvec_bound_parameters_and_results`, `facts::kernel_type_tests::subtype_predicates_bound_values`, `fileenv::tests::kernel_types_give_facts_from_oleans_and_packs` (`Fin.add`'s facts from its `.olean`, and the same from a pack); `typed_bounds_drop_the_tests_of_small_numbers` (facts read from an environment) | unit, integration |
| FR2 | slean-ir `facts::tests::primitives_bound_their_results`, `facts::tests::join_points_take_the_hull_of_their_jumps_and_widen`, `facts::tests::calls_take_their_callees_result_facts` | unit |
| FR3 | slean-ir `typed_bounds_drop_the_tests_of_small_numbers` (with the facts no big-number fallback runs; without them, the positive control, it does), `literal_divisors_drop_the_zero_test`; `oracle lean-tests` (the JIT and the AOT on) | integration |
| FR4 | slean-ir `typed_bounds_drop_the_tests_of_small_numbers` (a big number where the type says below 256 gives a scalar) | integration |
| FR5 | slean-ir `a_divisor_only_a_type_says_is_nonzero_keeps_its_zero_test` | integration |
| FR6 | slean-ir `object_code_depends_on_the_facts_it_read` | integration |
| FR7 | slean-ir `facts::tests::loops_keep_their_accumulators_in_range` (an accumulator taken modulo a literal is guarded, a counter and a parameter passed on are not), `a_loop_runs_its_in_range_copy_with_the_same_results` (the loop's results from inside and outside its ranges, a big number included); `oracle lean-tests` with `SLEAN_TUNE=jit-threshold=1` | unit, integration |
| FR8 | slean-ir `facts::kernel_type_tests::array_element_types_are_read` | unit |

## Decision log

### DEC-1 — Facts for the native backends, not typed LCNF

vjeux green-lit "Typed LCNF before proof erasure" on Dec 20 2026 (08:24 PT, through the coordinator: "Do all of that"): `Fin 256` as a byte, subtypes without overflow or zero tests, fixed-size vectors, typeclass specialization and purity facts for the native backends. Two facts shape where it lives. Spec 001 FR3 holds the compiler's saved output (`baseExt`, `monoExt`, `impureSigExt`, the IR) to the reference's, so LCNF's types and the IR cannot carry new information; and spec 015 makes the JIT and the AOT speed options that never change what a program prints. LCNF's types also no longer have the bounds (`toLCNFType` erases value arguments), so they come from the kernel types, which the `.olean` files and the environment keep. The facts are therefore side data the native backends compute when they compile, keyed by declaration (`JitEnv::facts`), with nothing saved. Rejected: keeping bounds in LCNF types (changes the saved LCNF and the IR, spec 001 FR3); a sidecar file written at elaboration (a new format to keep in step with the IR, for data the `.olean` already holds). Dec 20 2026.

### DEC-2 — Types bound the overflow tests, never memory safety or division

Bounds from types are only as true as the program's proofs, and Lean compiles code whose proofs are `sorry`. Code compiled with them therefore keeps every result a scalar (FR4: the `| 1` that turns a pointer into a wrong number costs one instruction and is a no-op on a true scalar) and keeps the zero test of a divisor only a type says is nonzero (FR5: two branch-free instructions, beside a division of tens of cycles). Under a false proof a program may then compute a different number than stock Lean, which DIFFERENCES.md records; it never crashes or corrupts memory. Rejected: trusting types for everything (a false proof would turn a big number's pointer into arithmetic on its address, and a division by zero into a trap); trusting them for nothing (no gain for the parameters of a function typed `Fin 256`). Dec 20 2026.

## Open questions

- **OQ1 — Loops across functions.** FR7 covers a loop that is one function's self tail calls; a loop through mutually recursive functions, or one whose step is a non-tail call, keeps no facts across its iterations.
- **OQ2 — Branches.** In the branch where `Nat.decLt x c` is true, `x < c`; FR2 does not refine ranges by branch conditions yet, so a loop counter below a small bound is not known small.
