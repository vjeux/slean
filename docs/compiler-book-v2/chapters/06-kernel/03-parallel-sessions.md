# Parallel work stealing, sessions and forward-reference resets

*Chapter 6, deep dive 3. Status: on in the evaluation-based kernel's parallel checks, used by `slean check` and by `leanchecker` under `SLEAN_KERNEL=nbe`.*

## Checking a library on many cores

Mathlib's `.olean` files hold about 790,000 declarations. Stock `leanchecker --fresh Mathlib` replays all of them into one kernel environment, one after another, on one thread. slean's evaluation-based kernel checks the same closure on every core:

| Check of Mathlib's `.olean` closure | Instructions | Wall time | Peak memory |
|---|---|---|---|
| stock `leanchecker --fresh`, one thread | 10,705.08 G | 1,845.41 s | 9,102 MB |
| `slean check --olean`, one thread per logical CPU | 1,296.49 G | 17.02 s | 24,803 MB |

*Mathlib's whole `.olean` closure, as reported in slean's performance table: best of 2 rounds on one AMD EPYC Genoa machine with 40 logical CPUs and 98.1 GiB. Stock `leanchecker` skips unsafe and partial constants, which slean checks.*

The time falls by a factor of 1,845.41 / 17.02 ≈ 108, and the instructions by a factor of 10,705.08 / 1,296.49 ≈ 8.3. The two runs differ in algorithm, checker and thread count, so the ratios do not split into separate causes. Memory goes the other way, 24.8 GB against 9.1 GB, because the whole closure is decoded into one store.

Parallel checking raises three questions, and this deep dive answers them in order. How can a worker keep its caches from one declaration to the next? How do workers divide the declarations and rebalance when some finish early? And when must a worker throw everything away?

## Caches kept across declarations

Each declaration in an export has an index in file order, its *order*. A declaration of order `k` may refer only to constants of order below `k`, and the kernel's environment enforces this: looking up a constant of order `k` or above, while checking declaration `k`, finds nothing.

A worker keeps its values, evaluation environments and memos from one declaration to the next. This span is a *session*, and it is what makes the caches pay: constants such as `Nat`, `List` and `Eq`, and the terms built from them, recur across many declarations of a library.

Keeping facts is safe in one direction. A fact about a term involves only the constants the term names, and the constants those depend on. If a worker checks declarations in increasing order, every fact it holds was learned for an earlier declaration, so every constant in it is visible to the current one.

> **Core invariant:** a worker that checks declarations in increasing order never consults a fact about a constant the current declaration cannot see.

The danger is in the other direction. Anything that makes a worker check an earlier declaration after a later one can break the invariant. The scheduler below does exactly that on purpose, so it needs a rule for it.

## Namespace order and contiguous parts

The workers do not take declarations in file order. They take them from a *work list* sorted in *namespace order*, the order Gruszka uses:

1. Group the declarations by the first two components of their namespace, so `Nat.Prime.two_le` joins the group `Nat.Prime`.
2. Order the groups by their first appearance in the file.
3. Keep file order within each group.

Declarations of one namespace mention the same constants and terms, so a worker that checks them together finds them in its caches. File order scatters a namespace over many modules, and so over many sessions. On the arena's Mathlib export, the specification reports about 10% fewer instructions and 15% fewer cycles for namespace order than for file order.

A position in the work list is not an order. Within a group the list keeps file order, but the next group can start with a declaration that comes earlier in the file.

Each worker starts with one contiguous part of the work list: with four workers, a quarter each. A part is a pair of positions packed into one 64-bit word, the next position to take and the end:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/decl.rs, Chunk::take, abridged
        let mut cur = self.0.load(Ordering::Acquire);
        loop {
            let (next, end) = unpack(cur);
            …
            match self.0.compare_exchange_weak(
                cur,
                pack(next + 1, end),
                …
            ) {
                Ok(_) => return Some(next),
                Err(c) => cur = c,
            }
```

The owner takes positions from the front of its part with a compare-and-swap, and an empty part, `next >= end`, gives nothing.

## Half stealing

Parts finish at different times, because declarations differ in cost by orders of magnitude. A worker whose part is empty *steals* the second half of another part. It prefers a part whose second half begins after the last work-list position it took, and among parts equally preferred, the longest:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/decl.rs, steal, abridged (comment omitted)
    let key = |w: u64| {
        let (n, e) = unpack(w);
        (last.is_none_or(|l| n + (e - n) / 2 > l), e - n)
    };
    …
        let mid = n + (e - n) / 2;
        if chunks[j]
            .0
            .compare_exchange(cur, pack(n, mid), Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            chunks[me].set(mid + 1, e);
            return Some(mid);
        }
```

The thief shrinks the victim's word to `(n, mid)` with one compare-and-swap, so the owner keeps the first half. It returns position `mid` to check now and makes `mid + 1` to `e` its own new part. A part with a single position left is taken whole.

The preference is a locality heuristic. A part further along the work list more often holds later declarations, which keeps the thief's caches valid, but it guarantees nothing: the reset rule below decides, from declaration orders.

> **Figure 6.11 — Four workers splitting one work list by half stealing** *(interactive)*
>
> - **Concept:** workers start with contiguous quarters and rebalance by taking the second half of another part.
> - **Initial state:** 32 positions in a row, split into four colored parts of 8; each worker's cursor at the start of its part. The model stipulates a cost per position: positions 0–7 cost 3 time units each, the others 1.
> - **Control:** one time slider. As time advances, cursors move right; when a part empties, its worker's color jumps to the second half of the longest part ahead of its last position, or of the longest part if none is ahead, and that part visibly splits.
> - **Caption:** The expensive first quarter ends up split among the workers.
> - **By hand:** a part from 6 to 16 is stolen at `mid` = 6 + (16 − 6) / 2 = 11; the owner keeps 6 to 10.

> **Core invariant:** the owner and a thief never take the same position, because both change the same 64-bit word, and a compare-and-swap succeeds for only one of them.

## Forward-reference resets

A valid export only refers to earlier constants, and the environment's visibility check rejects anything else when a declaration is checked from scratch. A worker's caches could answer without that check, and the reset rule keeps them from doing so.

A worker that has checked a declaration of order `l` may hold facts about constants of order up to `l`. If it next takes a declaration of order `k` below `l`, some of those facts may involve constants the new declaration must not see.

> **Figure 6.12 — The reset decision for a declaration taken out of order** *(static)*
>
> - **Concept:** for an ordinary declaration whose value is in the store, a worker keeps its caches only if the declaration names nothing at or after its own order.
> - **Content:** a number line of declaration orders 0 to 12, with the worker's latest checked order marked at 9. Two cases for the next declaration, an ordinary definition of order 5. First case: its terms name constants up to order 3, the table's entry is 4, at most 5, and the caches stay (slate). Second case: its terms name a constant of order 9, the entry is 10, more than 5, and the worker resets (rust).
> - **Caption:** For an ordinary declaration taken out of order, a constant named at or after its own order makes the worker forget.
> - **By hand:** an entry is one more than the largest order named: 3 + 1 = 4 ≤ 5 keeps the caches; 9 + 1 = 10 > 5 resets.

slean's rule: before a worker checks a declaration whose order is below the latest order it has checked, it drops everything it learned, unless the declaration names nothing at or after its own order:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/decl.rs, the worker loop, abridged
                        let own = u32::from(matches!(decls[k], ExportDecl::Inductive { .. }));
                        if latest.is_some_and(|l| k < l)
                            && (decl_terms(&decls[k])
                                .iter()
                                .any(|&e| orders.of(store, env, e) > k as u32 + own)
                                || names_own_ctor_or_rec(store, &decls[k])
                                || value_left_out(&decls[k]))
                        {
                            w.reset();
                            latest = None;
                        }
```

Here `k` is the declaration's order, `todo[pos]` for the work-list position the worker took, and `latest` is the largest order it has checked since its last reset. A declaration is safe when none of its terms names a constant at or after its own order.

For an inductive block, the block's own types count as visible, since its constructors name them. A block whose types or constructor types name its own constructors or recursors also forces a reset, because Lean's kernel rejects that.

A theorem whose proof is kept outside the store forces a reset too. Nothing is known about what the proof names until it is loaded.

### The constant-order table

Scanning a declaration's terms for the constants they name would cost as much as checking them. The workers instead share a *constant-order table*, `ConstOrders`, with one 4-byte word per expression of the store:

- 0: not filled yet;
- 1: the expression names no constant, or only constants of order 0;
- `m + 1`: the largest order of a constant it names is `m`;
- `u32::MAX`: it names a constant the environment does not know, or lies outside the table.

A background thread fills the table in one pass in id order, which works because a node's children always have lower ids than the node. A worker that needs an entry before the pass reaches it computes that entry itself, with an explicit stack.

> **Core invariant:** the table never understates. Every entry is at least one more than the largest order the term names, and the unknown cases give `u32::MAX`, which forces a reset whenever the declaration is taken out of order.

The table is allocated zeroed and written once per page before the workers start. A page that a worker reads before any write maps the kernel's shared zero page. The first write then replaces that mapping and interrupts every core running a worker. A comment in the code records that this cost 5% of the user cycles on the arena's Mathlib export.

### Alternatives to the reset rule

Two simpler rules fail on cost:

- **Reset at every backward jump.** Correct, but the specification reports 2–8% more instructions on the small lean-bench exports, which steal often and lose their caches each time.
- **Check in file order only.** No backward jumps, but namespaces scatter over many sessions, and the specification reports the 10% instruction and 15% cycle advantage of namespace order on Mathlib.

The specification turns the rule into a requirement: the verdict of `slean check -j N` must not depend on `N`, nor on the order in which the workers check declarations.

## Sessions of 2¹⁸ values

A session cannot grow forever. Its tables, the values, their memos, the hash-consing indexes and the memo maps, take about 100 bytes per value. Once they outgrow the caches, more of their lookups miss, and a miss can cost more than the fact it saves. A code comment gives the measurement behind the limit: on the arena's Mathlib export at 4 jobs, sessions of 2¹⁸ values took 366 G cycles against 409 G at 2¹⁹.

```rust
// slean (Rust): crates/slean-kernel/src/nbe/mod.rs
const SESSION_VALUES: usize = 1 << 18;
```

At about 100 bytes a value, a session of 2¹⁸ = 262,144 values takes about 26 MB. The limit is a policy between declarations, not a cap inside a check: before each declaration, a worker starts a new session once its values or its local expressions number more than 2¹⁸.

Starting a session clears everything that can hold a value id, and shrinks the tables back to a session's size, because a probe into a sparse table of many megabytes misses the caches however few its entries:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/mod.rs, start_session, abridged (comment omitted)
        let keep = self.keep;
        self.val_index.reset(keep);
        self.env_index.reset(keep);
        self.eval_memo.reset(keep / 2);
        self.deq_memo.reset(keep / 2);
        self.infer_memo[0].reset(keep);
        self.infer_memo[1].reset(keep / 2);
```

The direct-mapped caches are not cleared slot by slot. Each records which slots it wrote, so a short session clears only those, and a session that wrote more than a quarter of a table clears the whole table. This matters when a worker lives for a single declaration, as it does behind `addDecl`.

Two measures in the specification fit the hardware to the session:

| Change | Cycles | Instructions |
|---|---|---|
| sessions of 2¹⁸ values instead of 2¹⁹, tables sized to them | Mathlib export 11% fewer; LTS 15% fewer | 4% more |
| transparent huge pages for allocations of 4 MiB or more | LTS 21% fewer; mathlib-kernel-grh 12% fewer | not reported |

*Arena Mathlib export and the lean-bench exports LTS and mathlib-kernel-grh, `slean check`, as reported in slean's fast-kernel specification; the code's comment gives 4 jobs for the session row.*

On Linux, the allocator `HugePageAlloc` advises the kernel, with `madvise(MADV_HUGEPAGE)`, to back the whole 2 MiB pages inside every allocation of at least 4 MiB with huge pages; the kernel may or may not do so. Random reads across gigabytes of terms, values and tables otherwise miss the translation lookaside buffer more often. Builds that link Lean's runtime keep their own allocator.

### Larger sessions: fewer instructions, more cycles

A larger session keeps more facts and recomputes less. On one export the difference is large: lean-bench's `core-lake-parallel` runs `decide` over `Fin 16` to `Fin 23` in 12,000 declarations, and redoes shared work in each of its 51 sessions at 2¹⁸ values.

| Session size | `core-lake-parallel` | Mathlib export |
|---|---|---|
| 2¹⁸ values | 18.4 G instructions (51 sessions) | baseline |
| 2¹⁹ values | 5.3 G | not reported |
| 2²⁰ values | 2.3 G | 4.6% fewer instructions, 12% more cycles |

*Release builds, instructions in user mode, as reported in slean's list of performance opportunities; Gruszka takes 5.4 G on `core-lake-parallel`.*

Three attempts to get both measured as follows:

1. Rebuilding the values of the constant caches in the next session changed nothing.
2. Also keeping closed terms' evaluations and types, up to 2¹⁶ values, took `core-lake-parallel` to 3.8 G but cost the Mathlib export 23% more instructions and cycles.
3. Doubling the session size, up to eight times, after a session that ended within 512 declarations halved `core-lake-parallel` at 4 jobs, from 0.61 s to 0.30 s. It also cost 3% wall time and 0.3–0.7 GB at 4 jobs.

None of them is the default. What is missing is a signal that tells lost shared work from declarations that are merely heavy.

## Limits of the parallel checker

- **Which rejection is reported can vary.** When several declarations are invalid, workers stop after the first rejection they find, and the report names the lowest-numbered rejection found by then. The verdict is the same at any thread count; the named declaration may differ.
- **Small exports start cold once per worker.** Each part starts with empty caches, so an export too small to amortize them pays a session start per worker.
- **Memory grows with the closure.** `slean check --olean` decodes every module of the closure into one store, which is why its Mathlib peak is 24.8 GB.
- **A session boundary forgets shared work.** Exports whose declarations all share one expensive computation, like `core-lake-parallel`, redo it in every session.

## Sources

- slean:
  - [crates/slean-kernel/src/nbe/decl.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/decl.rs): `check_nbe_impl`, `Chunk`, `steal`, `namespace_order`, `names_own_ctor_or_rec` and the reset condition.
  - [crates/slean-kernel/src/nbe/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/mod.rs): `ConstOrders`, `zeroed_atomics`, `SESSION_VALUES`, `start_session` and `Dirty`.
  - [crates/slean-kernel/src/env.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/env.rs): constants with their orders.
  - [crates/slean-kernel/src/alloc.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/alloc.rs): `HugePageAlloc`.
  - [crates/slean-kcheck/src/olean_check.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kcheck/src/olean_check.rs): `slean check --olean` and its default thread count.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): parallel checking and verdict independence, namespace order, session size and huge pages, with their measurements.
  - [perf/README.md](https://github.com/vjeux/slean/blob/main/perf/README.md): the Mathlib `.olean` check against stock `leanchecker --fresh`.
  - [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): session sizes on `core-lake-parallel` and Mathlib, and the three attempts.
- Lean 4 v4.36.0:
  - [src/LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean): `replayFromFresh`.
  - [src/Lean/Replay.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean): `replay`, which skips unsafe and partial constants.
- Projects:
  - [jasisz/gruszka](https://github.com/jasisz/gruszka): the namespace order and the half-stealing schedule.
  - [leanprover/lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena): the Mathlib export.
