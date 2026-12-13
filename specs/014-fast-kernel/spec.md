**ID**: `014-fast-kernel` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: kernel perf · **Builds on**: spec 001, spec 004, spec 005

# The fast kernel

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`slean check` type-checks lean4export exports and .olean closures with the evaluation-based kernel (`slean-kernel/src/nbe`, the default; `--kernel ref` selects the substitution port of Lean's kernel). It exists to be fast: the target is to beat every checker of the Lean kernel arena, in instructions and wall time, on the arena's Mathlib export and the lean-bench exports. Speed never buys a different verdict. Every speedup is measured, and none may change what is accepted or rejected.

## Terms

- **Verdict**: accept, reject (the kernel found an error), or decline (slean could not decide within a resource limit; never presented as accept or reject).
- **Arena**: leanprover/lean-kernel-arena's test corpus, run by `cargo xtask oracle arena`, with the outcome each test expects.
- **Export reader**: `slean-export`, which builds the term store a check runs on.

## Requirements

- **FR1 — Arena verdicts.** On every arena test, `slean check` MUST give the expected outcome or time out. It MUST NOT accept a test that expects rejection, or reject one that expects acceptance. All 272 tests pass, none timing out (DEC-13 settled the one timeout, `corner-cases/eta-struct-major-and-no-whnf`).
- **FR2 — lean-bench accepted.** `slean check` MUST accept every lean-bench export (the oracle's `lean-bench` corpus, kernel mode).
- **FR3 — Mathlib accepted.** `slean check` MUST accept the whole Mathlib export and every Mathlib declaration from its .olean files (all 789,559 of the closure today).
- **FR4 — Parallel checking.** The verdict of `slean check -j N` MUST NOT depend on `N`, nor on the order the workers check declarations in. Workers share only immutable data: the frozen store, the environment and the table of the constants each term names. A worker that checks a declaration after a later one MUST first drop what it learnt if the declaration names a constant declared at or after it (for an inductive block: after it, or one of its own constructors or recursors in the types of its types or constructors), since a term of an invalid export can name a constant declared after it.
- **FR5 — The reader's store does not depend on threads.** The export reader MUST build the same store (`slean check --digest`) at any thread count, and with or without a contiguous expression block.
- **FR6 — Declines are not verdicts.** When the evaluation-based kernel reaches a resource limit, it MUST decline; so MUST the checker for a declaration with a term nested under more binders than the store's loose bound variable ranges keep (65,535 or more). A decline MUST NOT be reported as acceptance or rejection.
- **FR7 — Speedups are measured.** *(review)* A performance change to the kernel or the export reader MUST cite same-machine before/after numbers from `cargo xtask kbench` (instructions and wall) in its commit message, together with FR1–FR3 runs. A change that makes one export slower MUST name it.
- **FR8 — A frozen store reads every id below its counts.** Interning threads reserve ids in blocks, so an id below a count may never have been written. Freezing a store MUST make every such id readable as an unused slot (a hole), including ids in chunks no write allocated. Reading a frozen store MUST never touch unallocated memory.
- **FR9 — Inductive blocks.** When the evaluation-based checker type-checks an inductive block's own terms for the reference port, it MUST check each in the environment Lean's kernel checks it in: the types of the block's inductive types with none of the block's constants visible, its constructors' types with only its inductive types visible (not its constructors or recursors), and its recursors' types with the whole block visible, once the export's recursors are known to equal the ones the kernel generates.
- **FR10 — Kept supports are exact.** The support an expression node keeps (`ExprNode::support_mask`: the loose bound variables its term reads) MUST be exactly that set whenever it is present. It is present for every closed term but a `let` (empty), and for an open term of range at most 31 with no open `let` or open term of a larger range inside. The evaluation-based kernel trims closures and leaves unread arguments unevaluated by it (DEC-6): a missing variable would make it unsound.
- **FR11 — One NDJSON codec.** The export reader and `leanexport` MUST read and write the lean4export format through one codec, `slean-ndjson`. What it writes MUST be byte-identical to what the reference's `leanexport` writes for the same values, so that `leanexport`'s whole output (stdout and stderr) is the reference's for the same modules, flags and constants; its general parser and its byte-exact fast path MUST give the same record for every line the fast path accepts, and both MUST read back every record it writes.
- **FR12 — Theorem values outside the store.** A theorem whose value is `ExprId::NONE` (a slean-db database keeps proofs apart, spec 018 FR8) MUST be checked with the value its check's `TheoremValues` source gives, decoded into the overlay of the checker that needs it (the evaluation-based checker's or the reference port's) and dropped with that overlay's session; unfolding such a theorem MUST load its value the same way, and without a source the declaration MUST be declined, never accepted. The evaluation-based checker reads an overlay term's node from the overlay, and keeps what it learns about overlay terms only for the session. A worker that checks such a theorem after a later declaration first drops what it learnt (FR4: what its value names is not known before it is loaded). `slean check --olean --db=PATH` checks a database's declarations this way: its mapped store, records ordered by references (a proof is decoded once to find the constants it names), proofs loaded one at a time (the proof cache's budget, `SLEAN_DB_PROOF_CACHE_MB`, and its stored pages dropped every 4,096 proofs).
- **FR13 — The export reader builds on several threads.** The export reader MUST compute the expressions' cached data (hash, range, flags, support) on several threads when it reads with several: each chunk of the file is built by one thread, which builds at once the expressions whose children are built (below the store's built bound, or earlier in the chunk) and, once the chunks before are built, the rest, in id order. The store MUST be the one a single pass in id order builds (FR5).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle arena`; `a_proof_major_without_a_weak_head_normal_form_is_expanded`; `an_and_major_is_expanded` | corpus, integration |
| FR2 | `oracle lean-bench` | integration |
| FR3 | `oracle mathlib` | corpus |
| FR4 | `nbe_verdict_does_not_depend_on_threads`; `nbe_rejects_a_forward_reference_at_any_number_of_threads`; `nbe_backward_steal_forgets_later_constants` | integration |
| FR5 | `chunk_boundaries_do_not_matter`; `names_and_levels_across_chunks_do_not_matter`; `names_interned_by_parsers_do_not_matter`; `a_deferred_index_finds_the_same_expressions`; `reads_a_small_export`; `bulk_matches_interning_with_and_without_a_block`; `bulk_in_ranges_matches_one_pass`; `bulk_in_ranges_rejects_a_forward_reference` | unit |
| FR6 | `oracle arena`; `oracle mathlib` (both report declines in their own column, never as a pass or a failure); `a_declaration_nested_under_65536_binders_is_declined` | corpus |
| FR7 | `xtask kbench`; `review: performance commits carry kbench before/after numbers and name any export that got slower` | review |
| FR8 | `frozen_store_reads_reserved_unwritten_ids` | unit |
| FR9 | `nbe_rejects_a_constructor_type_naming_its_own_constructor`; `oracle arena` | integration |
| FR10 | `support_masks_are_exact_for_every_kind`; `oracle arena`; `oracle lean-bench` | unit |
| FR11 | `records_read_back`; `strings_as_lean_escapes_them`; `fast_path_agrees_with_the_parser`; `xtask export-diff` | integration |
| FR12 | `theorem_values_come_from_their_source`; `a_theorem_value_without_a_source_is_declined`; `a_database_is_checked_with_its_proofs` | integration |
| FR13 | `concurrent_ranges_match_one_pass`; `chunk_boundaries_do_not_matter`; `names_interned_by_parsers_do_not_matter` | unit |

## Decision log

### DEC-1 — Evaluation-based kernel by default

The default kernel evaluates terms to hash-consed values (normalization by evaluation, after nano-lean's design) instead of substituting into terms as Lean's kernel does. Sharing, memoization and comparison are cheap on values. The substitution port stays available as `--kernel ref`, and the evaluation-based kernel uses it for inductive types, quotients and unsafe or partial definitions. Rejected: optimizing the substitution port further, whose instantiation copies the terms that evaluation shares. Dec 8, 2026.

### DEC-2 — No structural comparison in `quick`

Lean's `quick_is_def_eq` compares terms structurally with its equivalence manager. The evaluation-based kernel has no structural comparison of values: most of such a comparison's work goes into pairs that turn out different. Two applications of the same definition compare their arguments within a step budget before either side reduces. Lazy delta remembers the forms each side unfolded through, and compares arguments when one side lands on a head the other side passed (nano-lean's `met_past`). Rejected: a structural comparison limited to applications whose head does not unfold. It makes core-bv-decide and core-wf-recursion about 4% faster and the arena Mathlib export about 2.5% slower. Dec 8, 2026.

### DEC-3 — Namespace order, one part per worker, sessions across declarations

The workers check declarations in namespace order: grouped by the first two components of their namespace, groups by first appearance, file order within a group (as gruszka). Each worker starts with a contiguous part of that order and takes half of the largest part left when it runs out. A worker keeps its values and caches from one declaration to the next, whatever their file order, because facts about a declaration's terms involve only the constants those terms name and earlier ones. It drops them only before a declaration that names a constant at or after its own position (FR4), which happens only in an invalid export. On the arena Mathlib export this order checks with about 10% fewer instructions and 15% fewer cycles than file order. Rejected: file order, which spreads a namespace's declarations over many modules and so over many sessions; and dropping the caches at every backward jump, which costs the small lean-bench exports 2-8% more instructions. Dec 8, 2026.

### DEC-4 — Small sessions, tables sized to them, huge pages for large blocks

A worker starts a new session after 2^18 values. Its tables (values, their memos, the hash-consing indexes, the memo maps) take about 100 bytes per value, and once they are larger than the caches hold, their misses cost more than the facts they keep save. The hash-consing indexes are sized for one session, tables that a large session grew are shrunk back when the next session starts, and the direct-mapped caches together take under 2 MB per worker. Against sessions of 2^19 values with the tables sized as before, the Mathlib export takes 11% fewer cycles and LTS 15% fewer, for 4% more instructions. The plain build's global allocator (`slean_kernel::alloc::HugePageAlloc`) asks for transparent huge pages on every block of at least 4 MB, because otherwise most random reads of terms, values and tables also miss the TLB: with it, LTS takes 21% fewer cycles and mathlib-kernel-grh 12% fewer. Builds that link Lean's or slean's runtime keep their own allocators. Rejected: sessions of 2^19 values or more (fewer instructions, more cycles), and 2^17 (2-4% more instructions again, for cycles that are lower on some exports and higher on others). Dec 8, 2026.

### DEC-5 — The export read overlaps parsing, interning and building

The reader parses chunks on the workers and interns names, levels and declarations in file order on one thread. Two fixers translate each chunk's expressions to store ids once the records before them are interned, and a builder computes the expressions' cached data in id order, so all of this happens while later chunks are still being parsed. The store's index is built at the end. On the arena Mathlib export the read takes 2.7 s instead of 4.8 s. Dec 8, 2026.

The workers intern the strings of names as they parse them, and, while the thread interning records is two rounds of chunks behind theirs, the names themselves whose prefixes some thread has already interned: names are hash-consed, so which thread interns one does not change the store (FR5). That thread was busy for the whole parse (1.75–2.05 s of names); the read takes 2.07 s instead of 2.5 s at -j4, and 1.7 s instead of 2.1 s at -j8. Rejected: the workers always interning names, which makes them the slower side at -j4 (1.95 s to parse). Dec 12, 2026.

`slean check` reads with the expression index deferred (`slean_export::ReadOptions::defer_index`): the read publishes the expressions unindexed, and the index is built (on twice the kernel's threads) beside the workers, which only the reference port needs (its overlays look terms up in the store); a lookup before it is done waits for it, or builds it. Dec 12, 2026.

### DEC-6 — Function types are instantiated along their Pi terms

The type of an application comes from the function's type, a Pi closure, instantiated with one argument after another; so does the expected type a lambda is checked against, binder by binder, and the type of an application value. While the closure's body is itself a Pi term, the checker walks the chain of Pi terms as a term and an environment, pushing each argument and evaluating each domain where it is compared, and makes a value only for the type left after the last argument. Making a closure for every intermediate type, only to instantiate it at once, was a third of the values the checker made. On the arena Mathlib export: 28% fewer values (205.5 M to 147.7 M), 17% fewer evaluation misses, 5.5% fewer instructions and about 6% fewer cycles. The instantiation cache that those closures fed still serves the comparison of binders and the types of lambdas. Dec 11, 2026.

An argument whose variable the rest of the chain never reads (bit 0 of the support of the binder's body, the table that trims closures) is pushed as the placeholder value, and not evaluated: environments that differ only in such arguments are one, so the domains and the resulting type evaluated under them are found again. On the arena Mathlib export: 10% fewer evaluations, 5.5% fewer evaluation misses, 1.6% fewer instructions and about 3% fewer cycles. Rejected: the same for the lambdas a beta step binds (`apply`), which saves 0.6% of the evaluation misses for 0.9% more instructions. Dec 12, 2026.

### DEC-7 — Inductive blocks type-check their own terms with the evaluation-based checker

The reference port checks an inductive block as Lean's kernel does (FR9), but the type checks of the block's own terms (the types of its types, its constructors' types, its recursors' types) go to the evaluation-based checker of the same worker, whose session caches already hold most of what those terms mention; the reference port, which starts each block with empty caches, keeps the structural checks (positivity, universes, the generated recursors and their comparison with the export). Constructor types are checked with only the block's inductive types visible, and the recursors' types only once the export's recursors are known to equal the generated ones; blocks with nested occurrences and unsafe blocks stay entirely in the reference port. On the arena Mathlib export the reference port's 7,133 blocks took 3.8 s instead of 5.6 s of CPU. Dec 11, 2026.

### DEC-8 — Expression nodes are 24 bytes

An expression node of the store keeps its kind, binder bits, loose bound variable range (16 bits, saturated from 65,535 up: FR6 declines a declaration with such a term) and four fields, and 28 bits of its structural hash with the four `HAS_*` flags in one word: 24 bytes instead of 32. The evaluation-based checker reads a node for every term it visits, and most of its time is spent waiting for memory. On the arena Mathlib export: 1.0 GB less memory (7.58 to 6.57 GB) and about 2% fewer cycles, for 0.5% more instructions (re-measured Dec 12 in alternating order, spec 005 FR9: cycles and wall lower in 5 of 6 rounds, median of the per-round cycle differences -6.9 G; the first figure, 2.5% fewer cycles and 2.6% less time, came from runs that always put the change second). A 16-byte node would also need the fourth field of `let` and the hash out of the node. Dec 12, 2026.

### DEC-9 — Expression nodes keep their support

An expression node's fourth field, used only by `let` (its body), keeps the node's support for every other kind (FR10), computed when the node is built from its children's, like its range and flags: the evaluation-based kernel reads a term's support from the node it has just read instead of from the shared support table, which it kept for the rest (ranges 32 to 63, and terms with an open `let` inside) until DEC-11; the reference port's loose-variable test reads it too. The node stays 24 bytes. Mapped stores are format v4 (`SLTERMv4`): v3 files are refused with a request to rebuild them. On the arena Mathlib export (6 rounds in alternating order, spec 005 FR9): 1.0% fewer instructions, and cycles and wall lower in every round (median of the per-round cycle differences -13.9 G, about 4%). Dec 12, 2026.

### DEC-10 — Spines and trimmed environments are written where they live

A new application value whose head is an application copies the head's spine and the new arguments straight into the spine arena, and a trimmed environment writes the values it keeps straight into the frame arena, where its lookup hashes and compares them (dropping them again when an equal frame exists): neither goes through a temporary first. Measured in alternating order (6 rounds, spec 005 FR9) on the arena Mathlib export: the spine copy (f744e48) saves 0.5% of the instructions and no measurable cycles (per-round differences from -12.5 to +13.1 G, median 0); the frame (a8983cc) saves 0.3% of the instructions and about 1.4% of the cycles (lower in 5 of 6 rounds, median difference -4.2 G). Their commits claimed 3.8% and 3.1% fewer cycles from runs that always put the change second, which favours it (spec 005 FR9). Dec 12, 2026.

### DEC-11 — Supports past the node's mask are memoized per worker

The evaluation-based kernel no longer keeps a shared support table of 8 bytes per expression of the store, written on every page up front (0.86 GB for the arena Mathlib export's 107 M expressions). With the support in the node (DEC-9), only 1.3% of the support queries get past it (12.0 M at -j 4, beside the export's 895 M evaluations: a `let` of range 2 or more, ranges 32 to 63, or an open `let` inside), and each worker memoizes those in a hash map with a direct-mapped cache in front (6.1 M masks computed across 4 workers), so the workers share no support table (FR4). On the arena Mathlib export (6 rounds in alternating order, spec 005 FR9): peak memory 6.52 → 5.82 GB (medians, −0.70 GB, −11%), instructions +0.15%, cycles within the noise (per-round differences from −15.0 to +18.3 G, median +2.7 G). The rest of the peak, measured at -j 4: the store 2.9 GB after the read, the deferred expression index's build +2.0 GB (perf/OPPORTUNITIES.md), the environment and the constant-order table +0.6 GB, the workers +0.1 to 0.2 GB. Dec 12, 2026.

### DEC-12 — The deferred expression index is built in two shard groups

The expression index `slean check` and slean-kcheck build after the read, beside the workers (the deferred index), no longer lays out every expression id with its hash at once, in growing vectors per shard and thread (12 bytes an expression: 1.3 GB for the arena Mathlib export's 107 M expressions, which stayed resident after the build and added to the check's peak). It counts each shard's expressions, sizes the tables, and lays out half of the shards at a time in one buffer it reuses and then frees (0.64 GB), each table still filled in one go from its ids in increasing order. On the arena Mathlib export (kbench, -j 4, 6 rounds in alternating order, spec 005 FR9): peak memory 5.76 → 4.81 GB (medians, −0.95 GB, −17%), wall unchanged (medians 26.9 and 26.7 s), cycles within the noise (per-round differences from −14.3 to +15.6 G, median +2.0 G), instructions +0.9% (two more passes over the nodes); the build takes 0.53 s instead of 0.21 s, beside the workers' start. The index built during the read when it is not deferred (`Store::bulk_index_exprs`) keeps the one-pass layout: grouped, the export read in 2.51 s instead of 2.31 s, for 0.83 GB less. slean-kcheck cannot skip the index: the reference port compares terms with its well-known constants by id, which stay canonical because a local term whose children are all in the store is looked up in it (4 to 8 M lookups a Mathlib check, the first from `Checker::new`). Dec 12, 2026.

### DEC-13 — Structure eta of a proof before its recursor reduces it

Before reducing a recursor's major premise, both kernels eta-expand it when its type is a structure (lean4 PR #15351), and now also when the structure is a proposition whose recursor eliminates into every universe (its fields are then proofs). `And.rec f h` becomes `f h.1 h.2` whether or not `h` reduces: by proof irrelevance `h` is its expansion. A proof need not have a weak head normal form (the arena's `corner-cases/eta-struct-major-and-no-whnf` builds one from Coquand's paradox), and reducing it first did not terminate, in slean and in Lean v4.36.0 alike: the arena's one timeout (OQ1, settled Dec 12). The arena expects either verdict there and on `eta-struct-major-and`, which slean now accepts. A proposition whose recursor eliminates only into `Prop` (such as `Exists`) is not expanded: a projection of its data fields is not a term.

## Open questions

None.
