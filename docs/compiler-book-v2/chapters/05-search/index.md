# Chapter 5 — Proof search and automation

*Type class resolution, discrimination trees, `simp`, `grind` and `bv_decide`*

Much of elaboration is search. The elaborator receives terms with holes (Chapter 4) and fills many of them by searching: for an instance of a type class, for a lemma whose left-hand side matches, for a case split that closes a goal, for a satisfying assignment. What leaves the search is a term, or a proof, that the kernel will check (Chapter 6).

Type class resolution and `simp` visit candidates in some order and keep the first that succeeds. So the order of the search is part of its result: two equally valid instances, or two lemmas that both apply, produce different terms depending on which is tried first. Other procedures search differently: `grind` saturates a set of facts, and `bv_decide` produces either a refutation or a counterexample. This chapter describes the order of each search, the data structures that produce it, and the limits that stop a search that does not finish.

## A tie between instances

```lean
-- Lean source
class Shape (α : Type) where
  name : String

def shapeName (α : Type) [s : Shape α] : String := s.name

instance : Shape Bool := ⟨"Bool"⟩
instance (priority := low) shapeNatLow : Shape Nat := ⟨"Nat/low"⟩
instance shapeNatA : Shape Nat := ⟨"Nat/A"⟩
instance shapeNatB : Shape Nat := ⟨"Nat/B"⟩
instance {α β : Type} [Shape α] [Shape β] : Shape (α × β) := ⟨s!"({shapeName α} × {shapeName β})"⟩
instance {α : Type} [Shape α] : Shape (List α) := ⟨s!"List {shapeName α}"⟩

#synth Shape Nat                         -- shapeNatB
#eval shapeName (List (Nat × Bool))      -- "List (Nat/B × Bool)"
```

Three instances of `Shape Nat` exist, all stored at the same leaf of the instance index. `shapeNatA` and `shapeNatB` have the default priority, and `shapeNatLow` a lower one. Resolution picks `shapeNatB`, the one declared last among the instances of highest priority, and swapping the two declarations makes it pick `shapeNatA`. Both are correct; the program's output depends on the order. The program and its outputs were run with stock Lean v4.36.0.

## Tabled resolution

Type class resolution is a search over instances, organized like tabled logic programming. Each distinct subgoal, as identified by its table key, gets a *generator node* that tries the matching instances one by one. Each partial application of an instance waiting for its own subgoals is a *consumer node*.

Subgoals are memoized in a table. A table key is the subgoal's type with its assignable metavariables, and its universe metavariables of the current depth, replaced by placeholders, `_tc.0`, `_tc.1`, and so on; other metavariables are left as they are. Two subgoals that differ only in the names of those metavariables share an entry. An entry records the answers found so far and the consumers waiting for more.

The main loop prefers resuming a waiting consumer with an available answer over generating a new candidate:

```lean
-- Lean 4 (stock): src/Lean/Meta/SynthInstance.lean
def step : SynthM Bool := do
  checkSystem
  let s ← get
  if !s.resumeStack.isEmpty then
    resume
    return true
  else if !s.generatorStack.isEmpty then
    generate
    return true
  else
    return false
```

## The order of candidates

A generator's candidates come from `getInstances`. It asks the instance index, a discrimination tree, for every instance whose type could unify with the subgoal, sorts them by priority, and appends the local instances of the context:

```lean
-- Lean 4 (stock): src/Lean/Meta/SynthInstance.lean, getInstances, abridged
      let result ← globalInstances.getUnify type
      -- Using insertion sort because it is stable and the array `result` should be mostly sorted.
      -- Most instances have default priority.
      let result := result.insertionSort fun e₁ e₂ => e₁.priority < e₂.priority
      …
          result := result.push { val := linst.fvar, synthOrder }
```

The sort is ascending and stable, and `generate` takes candidates from the end of the array: its index starts at the array's size and counts down. Three rules follow:

1. local instances, pushed last, are tried first;
2. among global instances, higher priority is tried first;
3. among equal priorities, the order the index returned is reversed. For instances stored at the same leaf of the index, that order is insertion order: declaration order within a module and import order across modules (Chapter 3). So the last-declared instance is tried first.

The priority names are fixed numbers: `low` is 100, `mid` 500, `default` 1000 and `high` 10000.

**Figure 5.1 — Candidate order for `Shape Nat`**

Swap the two default-priority declarations and the instance that resolution picks changes.

<!-- figure-spec
kind: interactive (control: one toggle "declaration order: A then B / B then A")
shows: the three `Shape Nat` instances as boxes in declaration order with their priorities (low 100, default 1000, default 1000); below, the array after the stable ascending sort; an arrow from the array's end showing `generate`'s countdown; the first candidate tried highlighted and the `#synth` answer printed.
data: A then B: sorted [shapeNatLow, shapeNatA, shapeNatB], tried first shapeNatB; B then A: sorted [shapeNatLow, shapeNatB, shapeNatA], tried first shapeNatA.
check: in both states, the low-priority instance is last in trial order.
-->

Two limits stop a search that does not finish. `synthInstance.maxHeartbeats`, 20,000 by default, bounds the allocations of one resolution problem, counted in thousands like `maxHeartbeats`. `synthInstance.maxSize`, 128 by default, bounds the number of instances used to build one solution.

## Discrimination trees

Instance lookup, `simp`'s lemma lookup and many other searches use a *discrimination tree*: a trie over terms, in which a term is flattened into a sequence of keys in prefix order.

```lean
-- Lean 4 (stock): src/Lean/Meta/DiscrTree/Types.lean, Key, abridged
  | star  : Key
  | other : Key
  | lit   : Literal → Key
  | fvar  : FVarId → Nat → Key
  | const : Name → Nat → Key
  | arrow : Key
  | proj  : Name → Nat → Nat → Key
```

A constant or free variable key records its number of arguments, so the flat sequence determines the tree shape. `star` matches anything. Keys are computed under reducible transparency, after `whnf`-style reduction of the term's head, and some arguments are replaced by `star` before they are indexed:

```lean
-- Lean 4 (stock): src/Lean/Meta/DiscrTree/Main.lean, ignoreArg
private def ignoreArg (a : Expr) (i : Nat) (infos : Array ParamInfo) : MetaM Bool := do
  if h : i < infos.size then
    let info := infos[i]
    if info.isInstance then
      return true
    else if info.isImplicit || info.isStrictImplicit then
      return !(← isType a)
    else
      isProof a
  else
    isProof a
```

Instance arguments, implicit arguments that are not types, and proofs are not indexed. The `#discr_tree_simp_key` command prints the keys of a lemma's left-hand side; this output is from stock Lean v4.36.0:

```
-- Lean 4 (stock): the output of #discr_tree_simp_key for Nat.add_zero and List.length_append
@HAdd.hAdd Nat Nat Nat _ _ 0
@List.length _ (@HAppend.hAppend (List _) (List _) (List _) _ _ _)
```

The children of a node are kept sorted by a fixed order on keys, `Key.lt`. The values stored at one leaf stay in insertion order, which is import order: within a leaf, matches come back in the order their modules were imported and their declarations added. Across leaves, the order follows the lookup's traversal ([deep dive 1](01-ties.md#order-through-the-index)).

## `simp`'s candidate order

`simp` rewrites with the first lemma that applies, and the order is again priority, then the order of the discrimination tree's results:

```lean
-- Lean 4 (stock): src/Lean/Meta/Tactic/Simp/Rewrite.lean, rewrite?, abridged
      let candidates := candidates.insertionSort fun e₁ e₂ => e₁.1.priority > e₂.1.priority
      let useBackward := backward.defeqAttrib.useBackward.get (← getOptions)
      for (thm, numExtraArgs) in candidates do
        checkSystem "simp"
        …
```

The sort is descending and stable, and the loop walks it from the front: the first successful candidate in the returned list wins. Among lemmas of equal priority, that favors the one the discrimination tree returned first, the opposite of type class resolution's tie rule. `simp`'s `maxSteps`, 100,000 by default, is a budget on the simplifier's work, counted in steps of its main loop, not in successful rewrites.

## `grind` and `bv_decide`

`grind` is a saturation procedure. It maintains an e-graph of the terms and equalities it knows, instantiates lemmas by E-matching against it, splits cases, and runs dedicated solvers in Lean v4.36.0: linear integer arithmetic (`cutsat`), commutative rings, linear arithmetic over ordered fields, associativity and commutativity, and orders.

`bv_decide` decides goals over fixed-width bit vectors by reduction to SAT:

1. the goal is reflected into a bit-vector expression and *bit-blasted* into an and-inverter graph (AIG);
2. the AIG is converted to CNF and written in the DIMACS format;
3. the SAT solver CaDiCaL searches for a satisfying assignment, and when there is none, writes an LRAT certificate of unsatisfiability;
4. the certificate, trimmed when the `trimProofs` option is set, is stored in the proof term;
5. the proof checks the certificate by evaluating `verifyBVExpr` with compiled code, through `nativeEqTrue`: the result is admitted by an axiom that trusts the compiled evaluation, not by kernel reduction. The soundness theorems `LRAT.check_sound` and `verifyCert_correct` are about the Lean definitions.

## Heartbeats and reproducibility

Most of these searches are bounded by heartbeats, and a heartbeat is an allocation ([Chapter 1](../01-objects/index.md#heartbeat-accounting)); the SAT solver behind `bv_decide` runs under its own timeout instead. A different candidate order explores different subgoals and allocates differently, so it can change not just the answer but whether a search finishes within its limit. An implementation that allocates fewer Lean objects for the same search counts fewer heartbeats, and lets a doomed search run longer than stock Lean does.

> **Core invariant:** candidate order decides which proof is explored first, and the heartbeats charged decide where a search is cut off. Matching Lean's limits therefore also requires matching its charges; a charge that never exceeds Lean's only prevents charging too much on the paths it covers.

## The design space of proof search

- **Resolution strategies.** Depth-first resolution, as in Prolog, can loop on left-recursive instances. Tabling memoizes subgoals and their answers, which breaks cycles among the finitely many subgoals a search revisits and lets answers be reused; it does not make a search that keeps generating new, distinct subgoals terminate. Lean's resolution is tabled.
- **Coherence.** A language can require that at most one instance applies, so that order never matters and no backtracking is needed. Lean allows overlapping instances and resolves them by priority and order, which is more flexible and makes order observable.
- **Term indexing.** Discrimination trees answer "which stored terms might match" with an imperfect filter followed by unification; substitution trees, path indexing and fingerprint indexing make other trade-offs between precision, update cost and memory.
- **Saturation.** Congruence closure with E-matching, the core of SMT solvers, finds equalities that rewriting in a fixed direction would miss, at the price of controlling instantiation.
- **Certificates.** A SAT solver's answer can be trusted, or checked: DRAT and LRAT certificates let a small checker confirm an unsatisfiability result without trusting the solver.

## slean's proof search

slean implements type class resolution and the discrimination trees line by line, with Lean's exact candidate order; on a 40-module sample of Mathlib this is performance-neutral, at 0.9995 times stock instructions. The departures concern heartbeats, the cost of building indexes, and `bv_decide`'s data structures.

## Deep dives

1. **[Search order is part of the input](01-ties.md)** shows how much depends on the tie rules, and which speedups were turned down because they changed an order.
2. **[Heartbeat charges in Rust code](02-heartbeats.md)** moves the cutoff of a doomed search closer to the point where stock Lean stops it.
3. **[Library-search indexes](03-library-search-indexes.md)** builds the index behind `exact?` in place, and maps saved per-module slices of it.
4. **[`bv_decide` over flat buffers](04-sat-pipeline.md)** rebuilds the certificate checker and the bit-blaster over flat arrays, node for node, and runs the solver in process.

## Sources

- Lean 4 v4.36.0:
  - [src/Lean/Meta/SynthInstance.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/SynthInstance.lean): generator and consumer nodes, table keys, `step`, `getInstances`, `generate`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize`.
  - [src/Init/Notation.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Notation.lean): the priority names.
  - [src/Lean/Meta/DiscrTree/Types.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/DiscrTree/Types.lean), [src/Lean/Meta/DiscrTree/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/DiscrTree/Basic.lean) (`Key.lt`), [src/Lean/Meta/DiscrTree/Main.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/DiscrTree/Main.lean) (`ignoreArg`, `mkPath`) and [src/Lean/Elab/Tactic/DiscrTreeKey.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Tactic/DiscrTreeKey.lean).
  - [src/Lean/Meta/Tactic/Simp/Rewrite.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/Rewrite.lean), [src/Lean/Meta/Tactic/Simp/Main.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/Main.lean) (the step count) and [src/Init/MetaTypes.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/MetaTypes.lean) (`defaultMaxSteps`).
  - [src/Lean/Meta/Tactic/Grind/](https://github.com/leanprover/lean4/tree/v4.36.0/src/Lean/Meta/Tactic/Grind): `grind` and its solvers.
  - [src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean) (`nativeEqTrue`), [src/Std/Tactic/BVDecide/Reflect.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Tactic/BVDecide/Reflect.lean) (`verifyCert`, `verifyBVExpr`) and [src/Std/Tactic/BVDecide/LRAT/Checker.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Tactic/BVDecide/LRAT/Checker.lean) (`check_sound`).
- slean: [specs/020-type-classes/spec.md](https://github.com/vjeux/slean/blob/main/specs/020-type-classes/spec.md) (the line-by-line resolution and its measured neutrality).
