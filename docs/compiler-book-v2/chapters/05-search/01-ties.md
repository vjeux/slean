# Search order is part of the input

*Chapter 5, deep dive 1. Status: on.*

A search that visits equally valid candidates in a different order can return a different answer. In Lean, three orders decide the answer of the searches in the [backbone](index.md): the stable sort of type class candidates by priority, read from the end; the stable sort of `simp` lemmas by descending priority, read from the front; and the insertion order of the values at a discrimination-tree leaf, which is import order.

None of these orders is specified as part of the language. They are consequences of the implementation, and a program that works in stock Lean depends on them without saying so. An implementation that wants the same results has to reproduce them exactly, including where they look accidental.

## How much depends on the ties

Every tie between equal-priority candidates is resolved by these orders. In one measured project of 794 files, reversing just the tie-breaking, so that equal-priority instances and `simp` lemmas are tried in the opposite order, broke 86% of its files. The proofs in those files were written, and tuned, against Lean's order: a `simp` call that closes a goal with one lemma choice leaves a different goal with the other, and an instance chosen differently produces a term that later steps no longer accept.

**Figure 5.2 — The two tie rules**

The same two equal-priority candidates, returned by the index in the order A, B: type class resolution tries B first, `simp` tries A first.

<!-- figure-spec
kind: static
shows: two columns. Left, type class resolution: candidates [A, B] after a stable ascending sort by priority, an arrow starting from the end, B highlighted as tried first. Right, simp: candidates [A, B] after a stable descending sort by priority, an arrow starting from the front, A highlighted as tried first.
data: two candidates of equal priority, stipulated to come back from the same matching leaf in the order A, B (their insertion order).
check: the highlighted candidate differs between the columns.
-->

The two rules are opposite, and both are fixed by a few lines of code: `getInstances` sorts with `insertionSort` ascending and `generate` counts down, while `simp`'s `rewrite?` sorts descending and loops from the front.

## Order through the index

The discrimination tree contributes its own order. The values at a leaf stay in insertion order, but candidates found at different leaves are not returned in one global insertion order: their order follows the shape of the lookup's traversal.

At each node, the matching lookup, `getMatchLoop`, first follows the `star` child, which it looks for only in slot 0 because `star` is the least key under `Key.lt`, and then the child for the term's own key. So a lemma indexed with a wildcard at some position comes back before one indexed with a constant there.

That makes the tree's small definitions part of the result. A `Key.lt` that no longer put `star` first would not reorder the two lemmas: the check of slot 0 would miss the wildcard child, and the lookup would lose the wildcard lemma altogether, as a lookup that skipped `star` edges would.

Not every change to the tree's code affects order. In one experiment, changing the hash of the `star` key changed no output: hashing decides where keys are stored, and here it did not change the order of the returned candidates.

## The measured cost of a faithful order

A faithful order does not have to be slow. slean's resolution follows Lean's line by line, with the same sorts, the same countdown and the same table, and on a 40-module sample of Mathlib it executes 0.9995 times stock Lean's instructions.

The cost of exactness appears elsewhere, in speedups that cannot be taken. A discrimination-tree lookup could skip computing the keys of terms reached only through a `star` edge, but computing a key can reduce a `match` and create fresh names, and the name generator's counter reaches the `.olean`. That change, and others like it, were turned down because they changed output ([Chapter 4](../04-elaboration/02-borrowing-hot-paths.md#fresh-names-during-discrimination-tree-lookup) has the details).

> **Core invariant:** candidate order, at every level from the index's leaves to the final sort, is an input of every search. A change to any of them is a change to the language as programs experience it.

## Rules for implementing a search

- **Reproduce the sorts, including their stability.** A stable sort and an unstable one return the same set in different orders.
- **Keep insertion order wherever values accumulate.** Leaves, tables and lists of candidates all carry import order.
- **Treat order as part of the interface.** A change to a sort, a traversal or an insertion point is a change users can observe, even when every candidate is still found.

## Sources

- Lean 4 v4.36.0: [src/Lean/Meta/SynthInstance.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/SynthInstance.lean) (`getInstances`, `generate`), [src/Lean/Meta/Tactic/Simp/Rewrite.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/Rewrite.lean) (`rewrite?`) and [src/Lean/Meta/DiscrTree/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/DiscrTree/Basic.lean) (`Key.lt`, insertion) and [src/Lean/Meta/DiscrTree/Main.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/DiscrTree/Main.lean) (`getMatchLoop`).
- slean: [ARCHITECTURE.md](https://github.com/vjeux/slean/blob/main/ARCHITECTURE.md) (the reversed-tie measurement) and [specs/020-type-classes/spec.md](https://github.com/vjeux/slean/blob/main/specs/020-type-classes/spec.md) (the order-sensitivity experiments and the 40-module measurement).
