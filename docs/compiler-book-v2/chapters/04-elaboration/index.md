# Chapter 4 — Elaboration and metavariables

*From syntax with omitted information to fully explicit terms*

The elaborator receives a command's syntax tree after macro expansion (Chapter 2) and the environment it is checked against (Chapter 3). It produces *terms*: fully explicit, typed expressions, which it sends to the kernel (Chapter 6) as declarations.

Most of what the elaborator outputs was never written. Users omit types, implicit arguments, instances and coercions, and the elaborator reconstructs them by inventing placeholders and solving for them. This chapter describes the representation of terms and placeholders, and the two operations at the center of solving for them: reduction to weak head normal form and the check for definitional equality.

## Holes in a term

Consider a small function:

```lean
-- Lean source
#check (fun x => x + 1 : Nat → Nat)
```

With `pp.explicit` on, stock Lean v4.36.0 prints what the elaborator built:

```
-- Lean 4 (stock): the output of #check with pp.explicit
fun x =>
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) : Nat → Nat
```

Every part of the output that is not in the source is a hole the elaborator filled:

- the type of `x`, from the expected type `Nat → Nat`;
- the three type arguments of the heterogeneous addition `HAdd.hAdd`;
- the instance `@instHAdd Nat instAddNat`, found by type class resolution;
- the literal `1`, which elaborates to `OfNat.ofNat Nat 1 _` with its own instance.

Without an expected type, the elaborator may have nothing to solve a hole with. In `#check id 5`, the type of `5` is unknown until the elaborator falls back to the *default instance* for numerals, which makes it a `Nat`:

```
-- Lean 4 (stock): the output of #check id 5 with pp.explicit
@id Nat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) : Nat
```

## Terms

Lean's terms are values of type `Expr`, with twelve constructors:

```lean
-- Lean 4 (stock): src/Lean/Expr.lean, abridged, doc comments omitted
inductive Expr where
  | bvar (deBruijnIndex : Nat)
  | fvar (fvarId : FVarId)
  | mvar (mvarId : MVarId)
  | sort (u : Level)
  | const (declName : Name) (us : List Level)
  | app (fn : Expr) (arg : Expr)
  | lam (binderName : Name) (binderType : Expr) (body : Expr) (binderInfo : BinderInfo)
  | forallE (binderName : Name) (binderType : Expr) (body : Expr) (binderInfo : BinderInfo)
  | letE (declName : Name) (type : Expr) (value : Expr) (body : Expr) (nondep : Bool)
  | lit : Literal → Expr
  | mdata (data : MData) (expr : Expr)
  | proj (typeName : Name) (idx : Nat) (struct : Expr)
…
```

`const` refers to a declaration, with its universe levels; `sort` is a universe; `app` applies a function to one argument, so `f a b` is `app (app f a) b`. `lam` and `forallE` are the binders for functions and function types, `letE` a local definition, `lit` a natural-number or string literal, and `proj` the `idx`-th field of a structure value. `mdata` attaches metadata without changing meaning.

## Bound and free variables

Lean represents variables in the *locally nameless* style. Inside a term, a variable bound by an enclosing `lam`, `forallE` or `letE` is a `bvar` with a de Bruijn index: the number of binders between the occurrence and its binder. A variable of the surrounding context is an `fvar` with a unique identifier, declared in a *local context* that records its name and type.

Elaboration moves between the two forms constantly. To work under a binder, the elaborator creates a fresh free variable and *instantiates* the body with it, replacing `bvar 0`. To build a binder from a term that mentions a free variable, it *abstracts* that variable, replacing it with a `bvar`.

> **Core invariant:** the functions that work in a local context, such as `inferType` and `isDefEq`, expect terms without *loose* bound variables, indices that point past the term's own binders. Every free variable such a term mentions is declared in the local context, and every metavariable it mentions in the metavariable context, described below.

## Cached data in every term

Each `Expr` node stores a 64-bit word of data computed when the node is built:

| Field | Bits | Meaning |
|---|---|---|
| hash | 32 | structural hash |
| approxDepth | 8 | approximate depth, used to reduce hash collisions |
| hasFVar | 1 | contains free variables |
| hasExprMVar | 1 | contains metavariables |
| hasLevelMVar | 1 | contains universe level metavariables |
| hasLevelParam | 1 | contains universe level parameters |
| looseBVarRange | 20 | one more than the largest loose bound variable index, and 0 for a term without loose bound variables; stock Lean's constructor rejects a range that does not fit in 20 bits |

The flags let traversals skip whole subterms. Substituting free variables can skip every subterm whose `hasFVar` is false, and instantiating bound variables every subterm whose `looseBVarRange` is 0.

## Metavariables

A hole is a *metavariable*, written `?m`: an `Expr` of the form `mvar id` that stands for a term not yet known. Its declaration records what any solution must satisfy: a type, a local context of free variables the solution may mention, and a kind. All declarations and solutions live in the *metavariable context*:

```lean
-- Lean 4 (stock): src/Lean/MetavarContext.lean
inductive MetavarKind where
  /-- Normal unification behaviour -/
  | natural
  /-- `isDefEq` avoids assignment -/
  | synthetic
  /-- Never assigned by isDefEq -/
  | syntheticOpaque
  deriving Inhabited, Repr
```

A *natural* metavariable is assigned freely by unification. A *synthetic* one, such as a pending instance, is meant to be solved by its own procedure, and unification avoids assigning it. A *synthetic opaque* one, such as a goal that a tactic must fill, is not assigned by unification by default; the configuration flag `assignSyntheticOpaque` lets a caller allow it.

The context stores assignments in persistent maps: `eAssignment` for terms, `lAssignment` for universe levels, and `dAssignment` for *delayed assignments*. A delayed assignment records that `?m` stands for another pending metavariable `?n` with a list of free variables to abstract over, and it takes effect once `?n` is fully solved. Each declaration also has a *depth*. Only metavariables created at the current depth may be assigned, whatever their kind, which lets a subcomputation, such as type class resolution, run without assigning the metavariables of its caller.

## The elaboration monads

Elaboration code runs in a stack of four monads, each a reader for its context over a state reference:

```lean
-- Lean 4 (stock): one line from each of src/Lean/CoreM.lean, src/Lean/Meta/Basic.lean,
-- src/Lean/Elab/Term/TermElabM.lean and src/Lean/Elab/Tactic/Basic.lean
abbrev CoreM := ReaderT Context <| StateRefT State (EIO Exception)
abbrev MetaM  := ReaderT Context $ StateRefT State CoreM
abbrev TermElabM := ReaderT Context $ StateRefT State MetaM
abbrev TacticM := ReaderT Context $ StateRefT State TermElabM
```

- `CoreM` holds the environment, the name generator, the messages and the caches, with the options, the current namespace, the open declarations and the heartbeat limit as context.
- `MetaM` adds the metavariable context, the local context, the caches of `whnf` and `isDefEq`, and the postponed universe constraints.
- `TermElabM` adds the pending synthetic metavariables and the elaborator's bookkeeping for errors and `let rec`.
- `TacticM` adds the list of goals.

## Postponement

The elaborator works top-down with an *expected type* when it has one. When a subterm cannot be elaborated yet, for example a structure instance `⟨1, 2⟩` whose type is still a metavariable, the elaborator *postpones* it: it creates a synthetic metavariable for the subterm and continues with the rest of the term, hoping to learn the missing type.

`synthesizeSyntheticMVars` later resumes the pending problems. How far it goes depends on its `postpone` argument:

1. resume the pending problems normally, as often as that makes progress;
2. resume them with postponement disabled, postponing errors;
3. apply *default instances*, such as `Nat` for a numeral of unknown type;
4. resume them with errors enabled, forcing each problem to report an error or commit to a best option;
5. run the pending tactic blocks;
6. report the problems that remain as stuck.

With the default, `.yes`, only step 1 runs, and problems may remain pending for a later call. With `.partial` or `.no`, a round in which step 1 makes no progress continues with steps 2 to 5, and any step that succeeds restarts the loop from step 1. Only `.no` reports stuck problems, as step 6, and then processes the postponed universe constraints.

Tactic blocks run late on purpose. A `by` block can see the goal only once its type is known, so the elaborator runs it after everything else has had a chance to fix that type.

## Weak head normal form

Many questions about a term depend only on its outermost shape. *Weak head normal form* is a term reduced just until its head cannot reduce further. `whnf` applies these rules:

- **beta:** `(fun x => b) a` becomes `b[x := a]`;
- **zeta:** `let x := v; b` becomes `b[x := v]`;
- **delta:** a constant unfolds to its definition, when the transparency setting allows it;
- **iota:** a recursor or `match` applied to a constructor reduces to the matching case;
- **projection:** a field projection of a structure instance reduces to the field.

The *transparency mode* decides which constants delta may unfold. Lean v4.36.0 has six, ordered `none` < `reducible` < `instances` < `implicit` < `default` < `all`. Proof automation such as `simp`, `rw` and type class resolution works at `reducible` or `instances`, where most checks fail fast; type checking of user terms works at `default`.

A function defined by structural recursion compiles to a definition through recursors, and unfolding that definition would expose recursor applications. *Smart unfolding* unfolds such a function to its `match` instead, using an auxiliary definition, so that the result reads like the source.

## Definitional equality

`isDefEq t s` tries to make two terms definitionally equal, assigning metavariables along the way. With metavariables present, it is a heuristic unifier rather than a complete decision procedure for higher-order unification, and the kernel checks the final declaration independently. Its entry point tries the cheap tests first:

```lean
-- Lean 4 (stock): src/Lean/Meta/ExprDefEq.lean, isExprDefEqAuxImpl, abridged, comments omitted
  checkSystem "isDefEq"
  whenUndefDo (isDefEqQuick t s) do
  whenUndefDo (isDefEqProofIrrel t s) do
  let t' ← whnfCoreAtDefEq t
  let s' ← whnfCoreAtDefEq s
  if t != t' || s != s' then
    isExprDefEqAuxImpl t' s'
  else
    let t ← instantiateMVars t
    let s ← instantiateMVars s
    let numPostponed ← getNumPostponed
    let k ← mkCacheKey t s
    match (← getCachedResult k) with
    …
    | .undef =>
      let result ← isExprDefEqExpensive t s
```

`isDefEqQuick` handles the cases decided by the shape of the two terms, such as literals, sorts, binders and metavariables. `isDefEqProofIrrel` decides two proofs of the same proposition by comparing their types. Only then does the check reduce both sides and, if neither changes, consult a cache before the expensive path. That path tries eta, projections, natural-number literals and applications, and unfolds definitions lazily, one side at a time, preferring the side whose head has the greater definitional height, roughly the one defined later.

The cache tier is chosen by one test: a problem whose terms contain metavariables, or that runs with a custom unfolding predicate, uses the *transient* cache, which is reset frequently; any other problem uses the *permanent* one. Both key the ordered pair of terms together with the configuration's key, and a result whose computation added a postponed constraint is not cached.

## Assigning metavariables

When one side is a metavariable applied to arguments, `isDefEq` tries to assign it. The classic decidable case is a *higher-order pattern*: a metavariable applied to distinct free variables, `?m x y`, which has at most one most general solution, obtained by abstracting those variables.

The local context decides which solution Lean picks. In this test, `?m : Nat → Nat` and `a : Nat` is a free variable, and the problem is `?m a =?= Nat.add a a`:

| Where `?m` was created | Assignment stock Lean v4.36.0 makes |
|---|---|
| outside the scope of `a` | `?m := fun a => a.add a` |
| inside the scope of `a` | `?m := a.add` |

When `a` is not in `?m`'s local context, a solution cannot mention `a`, so Lean abstracts every occurrence of it. When `a` is in the context, Lean instead matches the two applications first-order, `?m =?= Nat.add a` and `a =?= a`, and gets a solution that mentions `a` directly. Both assignments make the two sides equal.

Every assignment passes an *occurs check*: `?m =?= Nat.succ ?m` fails, because no finite term equals its own successor.

**Figure 4.1 — Solving `?m a =?= Nat.add a a`**

Move `?m` into or out of the scope of `a` and the assignment changes.

<!-- figure-spec
kind: interactive (control: one toggle "?m created outside / inside the scope of a")
shows: the local context (a : Nat) as a box, ?m's declaration drawn either outside or inside that box, the problem `?m a =?= Nat.add a a` below, and the assignment table with the resulting entry; outside: `?m := fun a => a.add a` with both occurrences of a highlighted as abstracted; inside: `?m := a.add` with the first-order match `?m =?= Nat.add a`, `a =?= a` drawn as two aligned pairs.
data: the two assignments printed by stock Lean v4.36.0 for this problem.
check: in both states, substituting the assignment into `?m a` gives a term definitionally equal to `Nat.add a a`.
-->

## The design space of elaboration

- **Type inference.** Hindley–Milner inference solves first-order unification problems and finds most general types without annotations, but it does not extend to dependent types. Lean combines checking against an expected type with inference, in the bidirectional style (surveyed by Dunfield and Krishnaswami, 2021), and fills the rest with metavariables.
- **Higher-order unification.** General higher-order unification is undecidable and can have infinitely many solutions. Restricting to higher-order patterns makes it decidable, and Lean adds approximations beyond patterns, such as the first-order match above, accepting that they can pick a less general solution.
- **Postponement.** Solving constraints in source order fails when information arrives later in the term. Postponing stuck problems, and escalating in a fixed order, makes elaboration depend less on the order in which the user wrote the term.
- **Variables.** Named variables need renaming to avoid capture. De Bruijn indices make terms canonical but require shifting the loose indices of a term that moves under a binder. Locally nameless terms use indices only under binders and unique identifiers everywhere else, which keeps both comparisons and context lookups simple. An evaluation-based checker, as in Chapter 6, represents bodies as closures instead.

## slean's elaborator

slean implements Lean v4.36.0's elaborator with the same algorithms, the same caches and the same order of attempts; its terms, messages and `.olean` files are meant to be identical to stock Lean's. Two properties of the term representation drive its departures from a line-by-line reading.

First, terms are *DAGs*. A term can share one subterm in many places, and a type that is small as a graph can be exponential as a tree, so a walk that can meet the same subterm many times should visit it once. Second, the elaborator's hot paths read terms far more often than they build them, so where compiled Lean borrows a term, Rust code should borrow it too, rather than take an owning reference.

## Deep dives

1. **[Traversals of shared terms](01-sharing-aware-walks.md)** keeps walks linear in the size of a term's graph rather than its tree.
2. **[Borrowed terms on the definitional-equality path](02-borrowing-hot-paths.md)** removes reference-count updates, and some allocations, from `isDefEq`, `whnf` and the discrimination tree, and keeps the replacement cache's results and allocations unchanged while it skips unchanged subterms.
3. **[Skipping repeated type class problems](03-wake-on-assignment.md)** measures an optimization that does not survive exactness: a skipped retry must replay its effects on the environment and the name generator.

## Sources

- Lean 4 v4.36.0:
  - [src/Lean/Expr.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean): `Expr`, `Expr.Data`, `instantiate`, `abstract`.
  - [src/Lean/MetavarContext.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/MetavarContext.lean): `MetavarKind`, `MetavarDecl`, `MetavarContext`, delayed assignments.
  - [src/Lean/LocalContext.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/LocalContext.lean): local contexts.
  - [src/Lean/CoreM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/CoreM.lean), [src/Lean/Meta/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Basic.lean) (the two definitional-equality caches), [src/Lean/Elab/Term/TermElabM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Term/TermElabM.lean) and [src/Lean/Elab/Tactic/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Tactic/Basic.lean): the monads.
  - [src/Lean/Elab/SyntheticMVars.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/SyntheticMVars.lean): `synthesizeSyntheticMVars`.
  - [src/Init/MetaTypes.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/MetaTypes.lean): `TransparencyMode`.
  - [src/Lean/Meta/WHNF.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/WHNF.lean) and [src/Lean/Meta/ExprDefEq.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/ExprDefEq.lean): `whnf`, `isDefEq`.
- slean: [crates/slean-meta/src/expr_def_eq.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/expr_def_eq.rs), [crates/slean-meta/src/meta_basic.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/meta_basic.rs) and [crates/slean-leanobj/src/instantiate_mvars.rs](https://github.com/vjeux/slean/blob/main/crates/slean-leanobj/src/instantiate_mvars.rs).
- Literature: Jana Dunfield and Neel Krishnaswami, [*Bidirectional Typing*](https://arxiv.org/abs/1908.05839), ACM Computing Surveys 2021.
