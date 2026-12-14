# Library-search indexes

*Chapter 5, deep dive 3. Status: in-place growth on; saved per-module slices on, saved only by long-lived processes by default.*

`exact?` and `rw?` search the whole library for a lemma that closes or rewrites the goal. Their index is a *lazy discrimination tree* over every imported constant: building it eagerly for Mathlib would take seconds, so entries are first pushed into the tree as *pending* values and only sorted into deeper nodes when a lookup first reaches them.

The index is built in every process that calls `exact?`, from the same imported constants every time. This article covers two costs of that design: a copy that made the tree's growth quadratic, and the rebuilding itself, which saved per-module slices avoid.

## Pending entries and in-place growth

Lean's lazy tree stores its nodes in an array indexed by `TrieIndex`, and adding a pending entry is a functional update of one node:

```lean
-- Lean 4 (stock): src/Lean/Meta/LazyDiscrTree.lean
def addLazyEntryToTrie (i:TrieIndex) (e : LazyEntry α) : MatchM α Unit :=
  modify (·.modify i (·.pushPending e))
```

Compiled Lean can perform this update in place when the node array, the node and its pending array are each exclusive: `modify` takes the node array out of the state, `Array.modify` takes the node out of its slot, and `pushPending` appends to the node's pending array ([Chapter 1](../01-objects/index.md#owned-and-borrowed-parameters-and-reset-and-reuse)).

A Rust version that read the node through a reference and cloned it kept a second owner of the node's arrays, so every push copied the whole pending array. That is quadratic in the number of entries under one head symbol, and a library such as Mathlib has heads with thousands of entries. On `exact?`'s first lookup over Mathlib, one thread spent about 6 s copying and freeing those arrays.

slean's version takes the node out of its slot and its pending array out of the node before pushing, and releases the node once its slot has been reset, as the compiled code does. The arrays and the children map are then updated in place.

| `import Mathlib` and one `exact?`, 40 jobs | Copying pushes | In-place pushes | Stock Lean |
|---|---|---|---|
| lazy index initialization (Lean's profiler) | 5.41 s, 5.48 s | 2.13 s, 2.16 s | 1.63 s |
| user-mode cycles | 122.96 G, 123.08 G | 111.86 G, 111.08 G | not measured |

*Builds run in the order copying, in-place, in-place, copying on one machine.*

## Rebuilding the index in every process

Even with in-place growth, a process that calls `exact?` computes the entries of every imported module, unless an index saved for exactly its import set applies, and the entries of a module depend almost entirely on that module. A process that imports Mathlib plus one more file recomputes what another process importing Mathlib alone has already computed.

slean saves a module's contribution once, as a *slice*, and maps it in every later process whose import contains the module. A slice holds the module's pushed entries in push order, and the constants for which computing an entry failed, as a compacted region whose dependencies are the import's own regions ([Chapter 3](../03-environment/02-import-images.md) describes such regions). Those failures are failures to compute index entries; the import itself succeeded.

## What a slice depends on

A slice is valid only when computing the module's entries would give the same result, so its key covers everything the computation reads:

- the search it serves, by role and entry function;
- the options and the recursion limit;
- the running binary;
- whether the environment is a module, and whether it imports the module with `import all`;
- the identities of the region files of the module and of its whole import closure;
- the reducibility statuses that imported attributes give the closure's constants.

The last item is easy to miss. A module can mark another module's definition as irreducible, and that changes which lemmas match a goal. A key without the statuses would reuse a slice computed under other statuses, and `exact?` would then fail to close a goal that stock Lean closes. Slices are used only while every status comes from the import. When no slice exists, or one does not apply, the module's entries are computed as in Lean.

> **Core invariant:** the index built from slices has the same entries in the same order as the one computed module by module, because slices keep push order and the task boundaries and the combining step are Lean's. Candidates, failures and heartbeats are therefore unchanged.

Saving a slice costs time and memory that a one-off command-line run should not pay, so by default only long-lived processes save slices; every process maps the slices that exist.

## Measured effect of slices

| `import Mathlib` and one `exact?` | Slices off | Slices mapped |
|---|---|---|
| 40 jobs | 5.67 s, 5.69 s | 4.17 s, 4.08 s |
| 8 jobs | 6.78 s, 6.85 s, 7.04 s | 4.31 s, 4.31 s, 4.26 s |
| 4 jobs | 9.76 s, 13.27 s, 8.24 s, 9.71 s | 4.47 s, 4.37 s |

*slean only, measured on one machine: wall time, slices saved by an earlier run, the whole-import index disabled; no stock comparison was made for this table. At 4 jobs, task clock falls from 18.5 s to 5.7 s.*

With slices, the lazy initialization on the thread that runs `exact?` drops from 1.8 s to 50 ms at 40 jobs.

## Rules for indexes rebuilt per process

- **Grow functional indexes in place.** Take a node and its arrays out before pushing, or every push copies.
- **Save per module, not per import set.** An import set rarely recurs exactly; its modules recur constantly.
- **Key on everything the entries read**, including attributes that other modules set on a module's declarations.

## Sources

- Lean 4 v4.36.0: [src/Lean/Meta/LazyDiscrTree.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/LazyDiscrTree.lean) (`addLazyEntryToTrie`, lazy evaluation of nodes) and [src/Lean/Meta/Tactic/LibrarySearch.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/LibrarySearch.lean) (`exact?`'s index).
- slean: [crates/slean-meta/src/lazy_discr_tree.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/lazy_discr_tree.rs) (in-place growth, slices).
- Measurements, as reported in commits [b82581630](https://github.com/vjeux/slean/commit/b82581630) (in-place growth) and [e60f75820](https://github.com/vjeux/slean/commit/e60f75820) (slices).
