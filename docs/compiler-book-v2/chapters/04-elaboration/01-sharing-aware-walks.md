# Traversals of shared terms

*Chapter 4, deep dive 1. Status: on.*

A Lean term is a DAG. Building `f a a` stores one pointer to `a` twice; it does not copy `a`. Terms built by elaboration share subterms all the time, and a term can be small as a graph and enormous as a tree.

Any function that walks a term recursively, child by child, walks the tree. On such a term it does exponential work, even though the term fits in a few kilobytes. This article shows where that happens in the elaborator, how a walk can visit each shared subterm once without changing its result, and what the change costs.

## A term that is small as a graph

Here is a macro that builds such a term:

```lean
-- Lean source: a workload from slean's tests, after lean4#16928
syntax "tower% " num term:max term:max : term
macro_rules
  | `(tower% $n $f $x) => do
    let mut body ← `(a)
    for _ in [:n.getNat] do
      body ← `(letI a := $f a a; $body)
    `(letI a := $x; $body)
```

`letI` is inlined during elaboration, so `tower% n f x` becomes `f (f … …) (f … …)`: a perfect binary tree of applications of `f` of depth n, over `x`. Counted as a binary tree of `f` applications, it has 2ⁿ⁺¹ − 1 nodes, including the leaves; counted as a DAG, n + 1, because each level's two arguments are the same object. In memory, each application `f t t` is two `Expr.app` nodes, so the stored term has about two `app` nodes per level.

A statement that mentions `tower% 20 f x` takes a few kilobytes of memory. A walk that does not notice sharing visits about two million logical nodes for it, and at depth 40, about two trillion.

**Figure 4.2 — Tree walk and DAG walk of a tower term**

Drag the depth and compare the nodes a tree walk visits with the nodes the term has.

<!-- figure-spec
kind: interactive (control: one slider "tower depth" 1..40)
shows: on the left, the term drawn as a DAG (one node per level, two arrows from each level to the one below); on the right, a log-scale chart of logical nodes against depth, one line for the binary tree of `f` applications (2^(d+1) − 1) and one for the DAG (d + 1). A note under the chart says that each `f t t` is stored as two `Expr.app` nodes. Measured instruction counts are not plotted; they stay in the table below.
data: the two formulas.
check: at depth 20 the tree has 2,097,151 nodes and the DAG 21.
-->

## Where the elaborator walks terms as trees

Three walks in Lean v4.36.0's elaborator recurse over a term without a visited set:

1. **`getFunInfo`'s `collectDeps`.** For each parameter of a function, it computes which earlier parameters the parameter's type mentions. `getFunInfo` caches its answers, but every cache miss walks the parameter types, and the walk follows every child of every node.
2. **The `linter.unusedSectionVars` check** in the elaboration of definitions. It asks, for each section variable, whether the variable occurs in the definition's header or value, with one `containsFVar` walk per variable and per term.
3. **`removeUnusedArguments?` in type class resolution.** It decides which binders of a subgoal its body still needs, with a `containsFVar` walk per binder and per retained type.

Each of these is linear on a tree-shaped term and exponential on a tower. Here is the first, in stock Lean:

```lean
-- Lean 4 (stock): src/Lean/Meta/FunInfo.lean, collectDeps, abridged
private def collectDeps (fvars : Array Expr) (e : Expr) : Array Nat :=
  let rec visit (e : Expr) (deps : Array Nat) : Array Nat :=
    match e with
    | .app f a         => whenHasVar e deps (visit a ∘ visit f)
    | .forallE _ d b _ => whenHasVar e deps (visit b ∘ visit d)
    | .lam _ d b _     => whenHasVar e deps (visit b ∘ visit d)
    …
    | .fvar ..         =>
      match fvars.idxOf? e with
      | none   => deps
      | some i => if deps.contains i then deps else deps.push i
    | _ => deps
```

`whenHasVar` skips subterms without free variables, using the flag cached in every node ([the backbone](index.md#cached-data-in-every-term)). A tower over a free variable `x` has the flag set on every node, so the skip never fires.

## Visiting each shared subterm once

The fix keeps a set of the nodes already walked and does not enter a node twice. For `collectDeps`, that cannot change the result:

> **Core invariant:** a subterm met a second time can add no new position to the result, because its first walk already appended every variable in it. The set of positions collected is the tree walk's, and `collectDeps` sorts it by index before returning, so the result is identical.

slean's walk collects the same positions and pays for the set only on large terms:

```rust
// slean (Rust): crates/slean-meta/src/fun_info.rs, collect_deps_visit, abridged
        fn first_visit(&mut self, e: &Expr) -> bool {
            if self.steps < TREE_STEPS {
                self.steps += 1;
                true
            } else {
                self.seen.insert(e.as_obj().addr())
            }
        }
```

The first 256 nodes are walked as a tree, without the hash set; the walk only counts its steps. Ordinary parameter types never fill that budget, so they never touch the set. Past the budget, a node is entered only if inserting its address into the set succeeds.

The set holds bare addresses. That is safe for this walk for two reasons. The root term is borrowed for the whole walk and keeps every subterm alive, so no address in the set can be reused during the walk ([Chapter 1](../01-objects/04-aba-ptrmap.md) covers the cases where it can). And what the walk computes for a subterm does not depend on where the subterm occurs. A walk whose result depends on the binder depth or the local context needs those in its key, and a walk that counts occurrences cannot skip repeats at all.

The linter check is restructured the same way: one walk marks every section variable that occurs in the header's type and in the variables' own types, visiting shared subterms once, and the value is walked only if some variable is still unmarked. It reports the same variables in the same order. Later versions of Lean make both changes upstream (lean4#17021).

## Measured effect

The workload states theorems over `tower% d f x` and checks them:

| Tower depth | Stock Lean v4.36.0 | Tree walk in slean | Sharing-aware walk |
|---|---|---|---|
| 22 | 19.22 G | 53.33 G, 2.41 s | 1.17 G, 0.35 s |
| 24 | 3.47 s | 209.83 G, 8.62 s | 1.19 G, 0.35 s |
| 26 | 12.8 s | not measured | not measured |
| 40 | estimated from doubling per level: days | estimated: doubling per level | 1.31 G, 0.38 s |

*User-mode instructions and wall time on an AMD EPYC Genoa machine; wall times on a busy machine. The outputs are identical to stock Lean's at depths 20, 22 and 24, and depth 40 prints the same warnings.*

The sharing-aware walk is flat: depth 40 costs barely more than depth 22. The tree walks double with every level.

## A visited set that went missing

The same failure appears whenever a walk with a visited set is rewritten without it. Lean's `MutualClosure.isApplicable` is written with `Expr.findExt?`, whose traversal caches the subterms it has visited. A Rust version of it that recursed over the children directly was exponential on shared terms. On one of Lean's elaboration tests it executed 23.2 G instructions against stock Lean's 5.1 G, 43.9% of them in that one walk.

The walk now keeps the addresses it has visited, as `findExt?` does. The general lesson: when a Lean function walks a term through a library traversal such as `find?`, `findExt?` or `replace`, the sharing behavior is part of the library, and a re-implementation has to reproduce it.

## Rules for walking terms

- **Assume every term is a DAG.** A recursive walk that can meet a shared subterm many times, without a visited set, is exponential on some input, and elaboration produces such inputs.
- **Check that skipping a repeat cannot change the result.** A revisit must add nothing new, and the key must include whatever the walk's result depends on, such as the binder depth.
- **Budget the bookkeeping.** A short tree walk before switching to a visited set keeps small terms as fast as before.

## Sources

- Lean 4 v4.36.0: [src/Lean/Meta/FunInfo.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/FunInfo.lean) (`collectDeps`), [src/Lean/Elab/MutualDef.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/MutualDef.lean) (`linter.unusedSectionVars` and `MutualClosure`) and [src/Lean/Meta/SynthInstance.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/SynthInstance.lean) (`removeUnusedArguments?`).
- Lean upstream: issue [lean4#16928](https://github.com/leanprover/lean4/issues/16928) and pull request [lean4#17021](https://github.com/leanprover/lean4/pull/17021).
- slean: [crates/slean-meta/src/fun_info.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/fun_info.rs) (`collect_deps_visit`), [crates/slean-elab/src/mutual_def.rs](https://github.com/vjeux/slean/blob/main/crates/slean-elab/src/mutual_def.rs) (the linter check), [crates/slean-elab/src/mutual_closure.rs](https://github.com/vjeux/slean/blob/main/crates/slean-elab/src/mutual_closure.rs) (`is_applicable`) and [tests/lean/meta/shared_terms_issue16928.lean](https://github.com/vjeux/slean/blob/main/tests/lean/meta/shared_terms_issue16928.lean) (the tower workload).
- Measurements, as reported in commits [356279dc9](https://github.com/vjeux/slean/commit/356279dc9) (`collectDeps` and the linter), [23c0b5b25](https://github.com/vjeux/slean/commit/23c0b5b25) (`isApplicable`) and [35c325ac0](https://github.com/vjeux/slean/commit/35c325ac0) (`removeUnusedArguments?`).
