**ID**: `028-sat` · **Created**: 2026-12-11 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-sat · **Builds on**: spec 001, spec 002, spec 003

# `bv_decide`'s SAT pipeline

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`bv_decide` bit-blasts a goal to CNF, asks CaDiCaL for an LRAT proof of unsatisfiability, loads and trims the proof, and proves the goal by native evaluation of `Std.Tactic.BVDecide.Reflect.verifyBVExpr`, whose `verifyCert` parses the certificate and replays it with `LRAT.check`. On Lean's `bv_decide` benchmarks the solver takes about half the time and loading and checking the proof most of the rest. The perf-sat track (spec 002 DEC-9) makes the Lean-side work fast without changing any outcome: the same goals succeed and fail with the same messages, and the same `.olean` files come out (spec 001 FR1–FR4). A faster solver that changes proofs is an opt-in mode (spec 001 FR8).

The checker and the parsers live in `slean-sat`, plain Rust with no Lean objects and no `unsafe` (spec 003 tier 3), so they are tested directly; `slean-sat-lean` replaces the compiled `Std` symbols with them (spec 002 DEC-5).

## Terms

- **Flat checker**: `slean_sat::lrat::check`, an LRAT checker over one `u32` buffer holding the formula and the proof, with one byte per atom for the assignment and an undo trail.
- **Bundled `cadical`**: the solver binary next to `lean` in the toolchain, `determineSolver`'s default.

## Requirements

- **FR1 — Lean's verdicts.** The flat checker MUST return the verdict of Lean v4.36.0's `Std.Tactic.BVDecide.LRAT.check proof cnf` on every input it accepts, malformed proofs included (ids in steps ignored, id `0` naming clause `1`, deletions of missing ids ignored, literals read in order during unit propagation, RAT exhaustiveness by raw ids, steps after the first empty clause unread, no empty clause meaning invalid). An input with a number it cannot hold (an atom beyond 2^31 - 2, an input literal beyond 64 bits, 2^32 clauses or words) MUST be refused (`Unsupported`), and the caller then uses Lean's checker.
- **FR2 — Lean's parsers.** `slean_sat::lrat::parse` MUST accept exactly the inputs Lean's `Std.Tactic.BVDecide.LRAT.parseLRATProof` accepts, in both the text and the binary format, and report the same actions with the same fields in the same order.
- **FR3 — Compiled `Std` code replaced, verdicts kept.** `Std.Tactic.BVDecide.LRAT.Internal.check` (behind `LRAT.check`) and `Std.Tactic.BVDecide.Reflect.verifyCert` (behind `bv_decide`'s proof term, via `verifyBVExpr`) MUST run the flat checker, `verifyCert` parsing the certificate with FR2's parser, and MUST give Lean's verdict on every input: what the flat encoding refuses or the parser rejects goes to the compiled original (kept as `slean_lean_<symbol>`). The replacements MUST be switchable and cross-checkable like any port (`SLEAN_RUST`, `SLEAN_RUST_CHECK`).
- **FR4 — Certificate loading.** `Lean.Meta.Tactic.BVDecide.LratCert.ofFile` MUST return exactly the text of Lean's `LRAT.lratProofToString` of the parsed proof (trimmed by `LRAT.trim` when `trimProofs`), with the same trace nodes and messages in the same order, step counts included. `slean_sat::lrat::cert_of_lrat` parses, trims and prints solvers' proofs over flat buffers: steps with consecutive ids from the first, hints naming earlier clauses, numbers within 32 bits. It MUST refuse every other input (`None`), which then goes through the ported code with Lean's own errors.
- **FR5 — CaDiCaL in process.** By default (`SLEAN_OFF=sat-inprocess` switches it off), `External.satQuery` on the bundled `cadical` (by resolved path) MUST give the verdict, the witness, the LRAT file and the exceptions the binary gives with the same arguments, watched with `runInterruptible`'s timeout and interrupt semantics; anything the binary itself would report (a rejected option or DIMACS file) runs the binary. The environment is read once, and without the variable nothing else changes. `SLEAN_LOG=sat-inprocess=<file>` also runs the binary and records whether verdict, witness and LRAT bytes are identical: the evidence on which the mode became the default (DEC-5).
- **FR6 — Solver portfolio, opt-in.** With `SLEAN_TUNE=sat-portfolio=N` (`N` instances, at most 64; `1` meaning none), FR5's in-process path MUST race `N` instances of the bundled solver: instance 0 with the binary's arguments, instance `k` with `--seed=k` added. The first refutation wins once `slean_sat::lrat::check_dimacs` accepts its proof against the DIMACS problem (else instance 0 runs alone); a satisfiable verdict is always instance 0's, so counterexamples are the binary's; the losers are terminated. Timeouts and interrupts behave as in FR5. Proofs, and so certificates and `.olean` files, may differ from the default mode's: the mode stays opt-in (spec 001 FR8).
- **FR7 — The DIMACS problem.** `runExternal` MUST give the solver exactly the text of Lean's `Std.Sat.CNF.dimacs cnf`. slean-sat's `DimacsWriter` writes it, through the same handle calls into the same temporary file; for an atom beyond its bound the compiled `dimacs` writes it instead, decided before anything is written. When the bundled solver runs in process (FR5), the text stays in memory and the file is written only if the binary runs.
- **FR8 — Answer cache, opt-in.** With `SLEAN_TUNE=sat-cache=<dir>`, an in-process query (FR5, FR6) MUST first look up its key, the BLAKE3 hash of the cache format, the linked solver's signature (`cadical-2.1.2`), the portfolio size, the solver's arguments and the DIMACS text. An entry whose recorded search time is under the query's budget (`timeout` seconds) is the answer: its proof bytes are written to `proofOutput` and its verdict and model returned. Every other query solves and records its satisfiable or unsatisfiable answer. A damaged entry MUST read as a miss.
- **FR9 — Flat bitblasting.** slean-sat's bitblaster (`slean_sat::bitblast`, over `slean_sat::aig`) MUST build exactly the AIG of Lean v4.36.0's `BVLogicalExpr.bitblast` (the same nodes at the same indices: `mkGateCached`'s ordering, cache and constant folding, every `BVExpr` operation's circuit in its order, the expression cache keyed by structure, no cache at the boolean level) and `Aig::to_cnf` exactly the clauses of `AIG.toCNF`, in order (`detectIte`'s if-then-else nodes included), so the DIMACS text equals `Std.Sat.CNF.dimacs` of Lean's CNF byte for byte; `relabelNat` renames only atoms, which `toCNF` never reads. Two callers use it, falling back to the compiled code for an expression with a width or a variable index past 32 bits: `Std.Tactic.BVDecide.Reflect.verifyBVExpr` (the CNF straight into FR1's buffer, then FR3's parse and check; the compiled original for a CNF or a certificate the buffer refuses), and `lratBitblaster`, whose AIG size, solver input (FR7's text) and counterexample (its atoms in node order) come from the flat AIG unless `graphviz` asks for Lean's. Each charges a heartbeat per node and per clause (spec 001 FR5); `SLEAN_OFF=sat-bitblast` switches both back to the compiled code.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lrat_random_cases_match_the_model`; `lrat_random_cases_match_lean`; `lrat_unit_propagation_reads_literals_in_order`; `lrat_id_zero_names_clause_one`; `lrat_rat_groups`; `lrat_numbers_beyond_the_buffer` | unit, integration |
| FR2 | `lrat_text_format_cases`; `lrat_binary_format_cases`; `lrat_formats_round_trip`; `lrat_random_bytes_parse_or_reject`; `lrat_parser_matches_lean` | unit, integration |
| FR3 | `oracle lean-tests` (the bv_decide tests, with --rust-check Std.Tactic.BVDecide.LRAT.Internal.Checker,Std.Tactic.BVDecide.Reflect) | integration |
| FR4 | `lrat_trim_cases`; `lrat_trim_refuses`; `lrat_trim_matches_lean`; `oracle lean-tests` (the bv_decide tests, with --rust-check Lean.Meta.Tactic.BVDecide.LRAT.Cert) | unit, integration |
| FR5 | `oracle lean-tests` (the whole corpus) with the SLEAN_LOG=sat-inprocess identity log; --variant SLEAN_OFF=sat-inprocess (the binary) | integration |
| FR6 | `lrat_check_dimacs`; `oracle lean-tests` (the bv_decide tests) with SLEAN_TUNE=sat-portfolio=4 | unit, integration |
| FR7 | `dimacs_writer_cases`; `dimacs_writer_atom_bound`; `oracle lean-tests` (the bv_decide tests) with SLEAN_LOG=sat-inprocess, which records whether the writer's bytes equal the compiled dimacs on every call | unit, integration |
| FR8 | `cache_entries_round_trip_or_miss`; `oracle lean-tests` (the bv_decide tests) run twice on one SLEAN_TUNE=sat-cache directory, the second run answered from it | unit, integration |
| FR9 | `gates_fold_constants_as_lean_does`; `cnf_of_a_gate_and_of_false`; `cnf_of_an_if_then_else`; `equal_expressions_are_blasted_once`; `wide_shift_distances_saturate`; `bitblast_random_cases_match_lean` (AIG sizes and DIMACS against Lean's compiled bitblaster on random expressions over every operation); `oracle lean-tests` (the bv_decide tests) with the SLEAN_LOG=sat-bitblast identity log (every tactic call's flat CNF against the compiled toCNF of the compiled bitblaster) and --rust-check Std.Tactic.BVDecide.Reflect | unit, integration |

## Decision log

### DEC-1 — A model, then Lean itself, as the checker's oracle

The flat checker is compared with a reference model written line by line from Lean's source (`slean_sat::lrat::model`) on 30,000 random inputs in every `cargo test`, and with Lean's own compiled `LRAT.check` (a `lean --run` driver, `tests/LratDiff.lean`) on 200,000 random inputs on demand: valid refutations, near misses and malformed proofs. The parser is compared with Lean's `parseLRATProof` the same way (`tests/LratParseDiff.lean`) on 200,000 random byte strings near both formats. Lean's code is the authority; the model makes the comparison cheap enough to run always. Dec 11, 2026. Since Dec 14, 2026 the comparisons with Lean (`*_match_lean`, the bitblaster's and the trimmer's included) run in every `cargo test` too, CI's included, against `$LEAN_SYSROOT`'s Lean v4.36.0 and at sizes that take a few seconds (1,000 checker inputs, 1,000 parser inputs, 60 proofs to trim, 500 expressions to bitblast); without a v4.36.0 `lean` they are skipped, and `SLEAN_SAT_CASES=200000` runs them at the sizes above.

### DEC-2 — `Std` modules swap like ported ones

`cargo xtask slean` swaps a `Std` module listed in `STD_REPLACED` (xtask/src/stdlib.rs) exactly as it swaps a ported module of Lean's: the symbols Rust defines bind for every caller, the originals stay linked as `slean_lean_<symbol>`, and the generated exports forward the module's other public functions to them (`verifyBVExpr` stays compiled and calls the replaced `verifyCert`). Only the executable code moves; the declarations stay Lean (spec 002 DEC-5). Dec 11, 2026.

### DEC-3 — CaDiCaL in process through its C++ API

The C API (`ccadical_*`) has no `read_dimacs`, and only `read_dimacs` reserves the header's variables and clause ids the way the binary does (`reserve_ids` is internal), which fixes the input clauses' ids `1..=n` that the proof's hints name. So slean-cadical (tier 1, spec 003) calls the solver's C++ member functions by their symbols, on a solver made by Lean's own binding, with the problem and the proof in memory streams. Dec 12, 2026.

### DEC-4 — The portfolio races seeds of one solver, not Kissat

Every racer must produce an LRAT proof that bv_decide's certificate path can trim and check. CaDiCaL writes LRAT natively; Kissat writes DRAT only, and turning DRAT into LRAT (a `drat-trim` pass) costs about as much as the search on the hard problems where a portfolio helps. Seeds diversify CaDiCaL enough: on the hardest proof of Lean's bv tests (35 s by default), seeds 1 and 2 and `--phase=0` take 31, 24 and 25 s. Kissat stays an opportunity (perf/OPPORTUNITIES.md). Dec 12, 2026.

### DEC-5 — In-process solving by default

In-process solving (`SLEAN_SAT_INPROCESS` then, `SLEAN_OFF=sat-inprocess` to turn it off since Dec 14) became the default once the identity log was clean over the whole `lean-tests` corpus: 346 solver calls, 314 refutations with byte-identical LRAT proofs, 31 satisfiable calls with identical witnesses (and identical partial proofs), and 1 call that times out on both sides (the timeout test). The binary stays the fallback for anything the in-process path cannot reproduce, and `SLEAN_OFF=sat-inprocess` switches it back on. The portfolio (FR6) stays opt-in: its proofs depend on timing. Approved by the coordinator, Dec 12, 2026.

### DEC-6 — A cache of answers, keyed by the problem

The bundled solver is deterministic: the same DIMACS text, arguments and solver give the same verdict, model and proof bytes (verified across clang, gcc and profile-guided builds of CaDiCaL 2.1.2 and the toolchain's binary). So a cache keyed by those (BLAKE3) replays exactly what solving would produce, and certificates and `.olean` files stay identical, while an unchanged `bv_decide` goal is answered in milliseconds when it is elaborated again. The portfolio size is part of the key because a portfolio's proofs depend on timing. A hit is used only when its recorded search time fits the query's timeout, so the cache never succeeds where solving would time out. The cache is opt-in (`SLEAN_TUNE=sat-cache`), approved by the coordinator. Dec 12, 2026.

### DEC-7 — Bitblasting over flat vectors, node for node

On `bv_decide_large_aig` (128-bit `smtUDiv` and multiplication), Std's compiled bitblaster, `toCNF` and their hash maps took 21.65% of the time, and allocation and reference counting of their boxed objects another 30%; the solver took 23.3%. So FR9 rebuilds the AIG over flat vectors instead of tuning the boxed one. Its indices and clause order must be Lean's, because the solver's proof, and through it the certificate stored in the `.olean`, depends on the exact DIMACS text. So the port follows every circuit literally rather than simplifying it, and a differential test against the compiled bitblaster guards it, with an identity log over the corpus. Approved as Phase 2 #22 of PLAN.md by the coordinator, Dec 12, 2026.
