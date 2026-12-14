# `bv_decide` over flat buffers

*Chapter 5, deep dive 4. Status: the flat checker, the flat bit-blaster and the in-process solver are on; the solver portfolio and the answer cache are opt-in.*

`bv_decide` proves goals about fixed-width bit vectors by handing them to a SAT solver and checking the solver's certificate ([the backbone](index.md#grind-and-bv_decide)). On Lean's `bv_decide` benchmarks the solver takes about half the time, and loading and checking its certificate most of the rest; on a large arithmetic benchmark, building the circuit takes a fifth.

Every stage outside the solver works on Lean objects: an and-inverter graph of boxed nodes in hash maps, clauses as arrays of boxed literals, a certificate as an array of actions. This article covers rebuilding those stages over flat arrays of integers, node for node, and running the solver in the same process, without changing a single verdict, certificate or `.olean`.

## Why the bytes must not change

The pipeline's output is fixed down to the byte:

1. the bit-blaster numbers the AIG's nodes in a particular order;
2. the CNF and its DIMACS text follow those numbers;
3. the solver's search, and so its LRAT proof, depends on the exact DIMACS text;
4. the certificate, trimmed when the `trimProofs` option is set, is stored in the proof term, and so in the `.olean`.

A bit-blaster that built a different but equivalent circuit, or numbered the same circuit differently, can produce a different certificate and a different `.olean`. The flat implementation therefore follows every circuit literally, in Lean's order, rather than simplifying it.

## A flat bit-blaster

On the benchmark `bv_decide_large_aig`, which bit-blasts 128-bit division and multiplication, the stock bit-blaster, the conversion to CNF and their hash maps took 21.65% of the time, and allocating and counting their boxed objects another 30%; the solver took 23.3%. Tuning the boxed representation could not remove the second share.

slean's bit-blaster builds the AIG over flat vectors and must produce exactly the AIG of Lean v4.36.0's `BVLogicalExpr.bitblast`:

- the same nodes at the same indices;
- the same gate cache, with the same ordering of a gate's inputs and the same constant folding;
- every bit-vector operation's circuit, in its order;
- the expression cache keyed by structure, and no cache at the boolean level, as in Lean.

Its conversion to CNF and its DIMACS writer produce exactly the text of Lean's `Std.Sat.CNF.dimacs`. For an atom beyond the flat writer's bound, the compiled writer runs instead, decided before anything is written.

## A flat certificate checker

The LRAT checker holds the formula and the proof in one `u32` buffer, keeps one byte per atom for the current assignment, and undoes assignments with a trail. It must return the verdict of Lean's `LRAT.check` on every input it accepts, whether or not the input is a well-formed proof.

The certificate parser accepts exactly the inputs that Lean's parser accepts, in the text and the binary format. Loading a certificate returns exactly the text Lean produces after parsing the solver's proof and, when `trimProofs` is set, trimming it.

## A changed trust boundary

In stock Lean, `bv_decide`'s proof term evaluates `verifyBVExpr` with compiled code, through `nativeEqTrue`, and `verifyBVExpr` checks the certificate with the compiled Lean checker. The soundness theorems `LRAT.check_sound` and `verifyCert_correct` are proved about those Lean definitions, so the compiled checker is the compilation of a verified program.

slean replaces the executable code behind `verifyCert` and `LRAT.check` with the flat checker; the declarations stay Lean's. The proof term is unchanged, but the native evaluation it trusts now runs Rust code, which `check_sound` does not cover. The Rust checker and parser are compared, on large sets of random inputs, against a reference model written from Lean's source and against Lean's own compiled checker and parser. Agreement on the compared inputs is evidence that the two implementations agree, not a proof that they agree on every input.

> **Trade-off:** a faster checker in exchange for trusting Rust code supported by differential comparison, where stock Lean trusts the compiled form of a verified Lean program.

## The solver in process

Stock Lean runs CaDiCaL as an external process, writing the DIMACS problem to a temporary file and reading the proof back from another. slean links the same solver and calls it through its C++ interface, with the problem and the proof in memory.

The C interface cannot be used: it has no `read_dimacs`, and only `read_dimacs` reserves the variables and clause identifiers the way the binary does. That reservation fixes the identifiers `1` to `n` of the input clauses, which the proof's hints name.

In-process solving became the default once it gave the binary's results on every solver call of Lean's test corpus: 346 calls, of which 314 refutations with byte-identical LRAT proofs, 31 satisfiable calls with identical witnesses, and 1 that times out on both sides. The binary remains the fallback for anything the in-process path cannot reproduce.

## Opt-in modes

Two further modes change timing-dependent behavior or rely on state outside the problem, so neither is on by default.

- **A portfolio** races several instances of the same solver with different seeds. The first refutation whose proof checks against the DIMACS problem wins, and a satisfiable verdict always comes from the first instance. Which instance wins depends on timing, so a portfolio's proofs can differ between runs even though each single solver is deterministic. A second solver, Kissat, is not used, because it writes DRAT proofs only, and converting DRAT to LRAT costs about as much as the search on the problems where a portfolio helps.
- **An answer cache** stores each solved problem's verdict, model and proof bytes, keyed by a hash of the cache format, the solver's version, the portfolio size, the solver's arguments and the DIMACS text. A single solver is deterministic, so a hit replays what solving would produce. A hit is admitted only when the search time recorded with it fits the query's timeout. That rule rests on the earlier run's measurement; it is not a guarantee about how long a fresh run would take on a differently loaded machine.

## Rules for replacing a verified pipeline stage

- **Reproduce bytes, not just meaning.** When a later stage's output depends on exact text, an equivalent intermediate result is a different result.
- **State the trust boundary.** A replacement for compiled verified code needs its own evidence, and the proof term does not show the difference.
- **Keep the original as a fallback** for every input the replacement cannot reproduce.

## Sources

- Lean 4 v4.36.0: [src/Std/Tactic/BVDecide/Reflect.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Tactic/BVDecide/Reflect.lean) (`verifyCert`, `verifyBVExpr`, `verifyCert_correct`), [src/Std/Tactic/BVDecide/LRAT/Checker.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Tactic/BVDecide/LRAT/Checker.lean) (`check_sound`), [src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean) (`nativeEqTrue`) and [src/Std/Sat/CNF/Dimacs.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Sat/CNF/Dimacs.lean) (`dimacs`).
- slean:
  - [crates/slean-sat/src/lrat/check.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat/src/lrat/check.rs) and [crates/slean-sat/src/lrat/format.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat/src/lrat/format.rs): the flat checker and the certificate formats.
  - [crates/slean-sat/src/aig.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat/src/aig.rs), [crates/slean-sat/src/bitblast.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat/src/bitblast.rs) and [crates/slean-sat/src/lrat/dimacs.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat/src/lrat/dimacs.rs): the flat bit-blaster and the DIMACS text.
  - [crates/slean-cadical/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-cadical/src/lib.rs) and [crates/slean-sat/src/cache.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat/src/cache.rs): the in-process solver and the answer cache.
  - [crates/slean-sat-lean/src/lrat.rs](https://github.com/vjeux/slean/blob/main/crates/slean-sat-lean/src/lrat.rs): the replacement of the compiled checker behind `verifyCert`.
  - [specs/028-sat/spec.md](https://github.com/vjeux/slean/blob/main/specs/028-sat/spec.md): the requirements, the comparisons, the identity log over the corpus, the profile of `bv_decide_large_aig`, and the decisions on the C++ interface, the portfolio and the cache.
