# Normalization by evaluation with trimmed closures

*Chapter 6, deep dive 2. Status: on in the evaluation-based kernel, which `slean check` uses, and which `leanchecker` and `addDecl` use under `SLEAN_KERNEL=nbe`.*

## Substitution in function types

Every application the kernel checks needs a function type instantiated with an argument. Take a function with this type, and an application of it to four arguments, the two implicit ones written out with `@`:

```lean
-- Lean source (illustrative)
map : {α β : Type u} → (α → β) → List α → List β
@map Nat String toStr xs
```

Stock Lean's kernel checks the four application nodes from the inside out. At each node it takes the Pi type of the function so far and substitutes the next argument into its body:

```cpp
// Lean 4 (stock): src/kernel/type_checker.cpp, infer_app, abridged
    if (!infer_only) {
        expr f_type = ensure_pi_core(infer_type_core(app_fn(e), infer_only), e);
        expr a_type = infer_type_core(app_arg(e), infer_only);
        expr d_type = binding_domain(f_type);
        …
        } else if (!is_def_eq(a_type, d_type)) {
            throw app_type_mismatch_exception(env(), m_lctx, e, f_type, a_type);
        }
        return instantiate(binding_body(f_type), app_arg(e));
```

That is four calls to `instantiate`, and each one rebuilds the nodes above every occurrence of the substituted variable, as the backbone's Figure 6.2 shows. Infer-only mode batches the substitutions with `instantiate_rev`, but a declaration's type and value are checked in check mode.

An evaluation-based kernel avoids the copying altogether: it pushes each argument onto an evaluation environment. The trouble starts one level down. A naive evaluator makes a new *closure* for every intermediate function type, only to apply it to the next argument at once.

slean's specification measured exactly that waste. Those short-lived closures were a third of all the values the kernel made on the arena's Mathlib export. This deep dive describes the evaluator, then the two techniques that remove such waste: trimming closures to the variables they read, and walking function types without closures.

## Values, evaluation environments and closures in `slean-kernel`

A *value* is what evaluating a term produces: a sort, a literal, a closure, or a neutral head with its arguments. A value need not be in weak head normal form: a constant, or an application of one, can still unfold later. Each value is one 20-byte node in the worker's value arena, and its tag says how the four fields `a` to `d` are used:

| Tag | `a` | `b` | `c` | `d` |
|---|---|---|---|---|
| `Lam` | the `Lam` term | evaluation environment | universe substitution | — |
| `Pi` | the `Pi` term | evaluation environment | universe substitution | the domain's value |
| `Const` | name | universe level list | — | — |
| `App` | head | offset of the argument spine | number of arguments | hash of the spine |

*From the tags of `crates/slean-kernel/src/nbe/value.rs` and, for `App`, from `mk_apps` and `mk_spine` in `crates/slean-kernel/src/nbe/mod.rs`, which build that layout.*

A `Lam` value is a closure: the lambda's term in the store, an *evaluation environment* that gives values to the term's loose indices, and a universe substitution. A `Pi` value is the same, plus the value of its domain.

An application of a constant, a free variable or a projection is a *neutral* value: its head and a spine of arguments kept in a separate arena, so `f a b c` is one value, not three nested ones. A neutral headed by a constant may still unfold when the kernel needs its weak head normal form.

An evaluation environment is a hash-consed list of values, innermost index first. It is either a value pushed onto another evaluation environment or a *frame* that holds several values in a row. A run of more than eight pushes collapses into a frame, so finding `#i` never walks more than eight links.

Everything is hash-consed per worker: values, evaluation environments and universe substitutions. Building a value that is already stored returns the stored value's id.

> **Core invariant:** within one worker session, two values with equal ids are the same stored value, so every memo attached to a value is shared by every route that builds it. Definitionally equal values can still have different ids.

Each value carries a memo of four results: its `whnf_core`, its `whnf`, its type, and what it unfolds to. Other results live in tables keyed by ids, as the fourth deep dive describes.

### Evaluation and application

Evaluation turns a term and an evaluation environment into a value. A variable is a lookup in the evaluation environment; for other terms, caches come first:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/eval.rs, eval_node, abridged
        let env = if n.loose_bvar_range() == 0 {
            EnvId::EMPTY
        } else {
            env
        };
        …
        if env == EnvId::EMPTY {
            let slot = (e.0 as usize) & (EVAL_CLOSED - 1);
            let c = self.eval_closed[slot];
            if c.0 == e.0 && c.1 == sub.0 {
                return Ok(V(c.2));
            }
        } else { … }
```

A term without loose indices is evaluated in the empty evaluation environment, wherever it was reached. Its result is cached by the term's id and its universe substitution, since such a term can still mention universe parameters. Direct-mapped caches sit in front: 2¹⁵ entries for closed terms and 2¹⁴ for open ones, keyed by term, evaluation environment and substitution. A closed term's miss falls through to a hash map; an open term's goes to evaluation proper.

Evaluating a lambda makes a closure without looking inside the body. Applying it is where beta reduction happens:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/eval.rs, apply, abridged (comment omitted)
                Tag::Lam => {
                    let (sub, mut env) = (Sub(n.c), EnvId(n.b));
                    let mut body = ExprId(n.a);
                    loop {
                        let b = self.ex(body);
                        if b.kind() != ExprKind::Lam || i >= args.len() {
                            break;
                        }
                        env = self.push(env, args[i]);
                        i += 1;
                        body = b.binder_body();
                    }
                    f = self.eval(body, env, sub)?;
                }
```

Here is `(fun x => fun y => x) a b` as a cascade:

1. The head evaluates to a closure: the term `fun x => fun y => #1` with the empty evaluation environment.
2. `apply` pushes `a`, sees another lambda, and pushes `b`. The evaluation environment is now `[#0 = b, #1 = a]`.
3. It evaluates the innermost body, `#1`, which is a lookup: the value of `a`.

No term was rebuilt. The term `fun y => #1` was never even visited as a value.

Two closures are compared without turning them back into terms. The kernel opens one fresh free variable of the domain's type, applies both closures to it, and compares the results. A free variable that is no longer in scope is reused for a later binder of the same type, so the values built under it are found again.

## Closures trimmed to their support

Hash-consing gives a value that is built twice one id, but closures make that fragile. A closure records a whole evaluation environment, including slots its body never reads, so two closures with the same body can differ in a slot nothing will ever look at.

> **Figure 6.8 — A closure trimmed to its support** *(interactive)*
>
> - **Concept:** a closure that keeps only the slots its term reads stays one value when the other slots change.
> - **Initial state:** the evaluation environment `[#0 = c, #1 = b, #2 = a]` and the lambda `fun y => f #3 y`; inside the body, `#3` is the outer `#2`, so the lambda's support is `{#2}`. Two rows of closures: untrimmed, holding `[c, b, a]`, and trimmed, holding the frame `[_, _, a]`.
> - **Control:** one slider that steps `b` and `c` through four different value pairs. Each step adds a new box with a new id to the untrimmed row, while the trimmed row keeps pointing at the same box, whose memo hit count rises.
> - **Caption:** Four evaluation environments give four untrimmed closures and one trimmed closure.
> - **By hand:** the support mask is `0b100` = 4, so 1 of the 3 slots is kept.

This is what the support masks of the first deep dive are for. Before it makes a closure, the evaluator trims the evaluation environment to the term's support:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/mod.rs, trim, abridged
    fn trim(&mut self, env: EnvId, e: ExprId) -> EnvId {
        let k = self.ex(e).loose_bvar_range();
        …
        let mask = self.support(e);
        if mask == u64::MAX {
            return env;
        }
        …
            let x = if mask & (1 << i) != 0 {
                v
            } else {
                self.w.dummy
            };
        …
```

A term without loose indices gets the empty evaluation environment. Otherwise the trimmed evaluation environment has exactly `k` slots, one per index below the term's range. A slot the term reads keeps its value, a slot it does not read gets a placeholder, the constant `dontcare`, and the frame is then hash-consed like any other evaluation environment.

When the support is unknown, which happens above range 63, the closure keeps its whole evaluation environment. Trimming is an optimization that degrades to no trimming, never to a wrong evaluation environment.

Trimming is what lets closures be shared. Two closures over the same body, built in evaluation environments that agree on the body's support, trim to the same frame and become one value with one id. The memos attached to that value are found again, and evaluations under the trimmed frame hit the open-term cache.

The inference cache goes further. An open application inferred under one evaluation environment answers for another that agrees with it on every slot the term reads, a check the kernel performs with the mask.

> **Core invariant:** trimming is sound because a kept support never omits a variable the term reads. A missing bit would hand the body `dontcare` where it reads a real value.

## Function types instantiated along Pi terms

Back to `@map Nat String toStr xs`. With closures alone, inferring its type would make three intermediate Pi closures, one after each of the first three arguments, each applied once and dropped.

slean's `infer_app` walks the chain of Pi terms instead. It keeps a term and an evaluation environment, and makes a value only for the type left after the last argument:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/infer.rs, infer_app, abridged
                if !infer_only {
                    self.check_arg(a, &an, env, sub, d)?;
                }
                …
                let x = if self.reads_binder(body, &bn) {
                    self.eval_node(a, &an, env, sub)?
                } else {
                    self.w.dummy
                };
                tenv = self.push(tenv, x);
                …
                ft = self.eval_node(body, &bn, tenv, s)?;
```

Each step checks the argument against the current domain, pushes the argument, and moves to the next Pi term while arguments remain and the body is again a Pi term. In check mode, the next domain is evaluated to check the next argument; the type left after the last argument is evaluated once.

The test `reads_binder` adds a second saving. It asks whether the rest of the chain reads the variable this binder binds, which is bit 0 of the body's support. An argument that nothing reads is pushed as the placeholder: it is not evaluated to build the type, although it is still type checked against its domain.

> **Figure 6.9 — Instantiating `map`'s type along its Pi terms** *(static)*
>
> - **Concept:** the walk evaluates only the arguments the rest of the type reads, and makes no intermediate closure.
> - **Content:** the type `{α β : Type u} → (α → β) → List α → List β` as a chain of four Pi nodes, with the arguments `Nat`, `String`, `toStr`, `xs` beside them. `Nat` and `String` are drawn evaluated (slate), `toStr` and `xs` as `dontcare` placeholders (grey), because the bodies `List α → List β` and `List β` do not read them. The final evaluation environment `[_, _, String, Nat]` sits under `List β`, which evaluates to `List String`. A crossed-out row above shows the three Pi closures a naive evaluator would make.
> - **Caption:** Two of the four arguments are evaluated to build the type; in check mode the domains are evaluated too, to check the arguments.
> - **By hand:** 4 arguments − 2 unread = 2 evaluated; 4 − 1 = 3 closures not made.

Placeholders also improve sharing. Every application of `map` to `Nat` and `String` reaches the same evaluation environment `[_, _, String, Nat]`, whatever function and list it is given, so the domains and result types evaluated under it are found again.

Comparison and lambda checking use the same walk. `check_lam` follows the expected type's Pi chain beside the lambda's binders, and `def_eq_binding` follows two chains of binders side by side.

The specification records both steps on the arena's Mathlib export:

| Change | Values | Evaluations | Evaluation misses | Instructions | Cycles |
|---|---|---|---|---|---|
| walk Pi chains instead of making closures | 205.5 M → 147.7 M (28% fewer) | not reported | 17% fewer | 5.5% fewer | about 6% fewer |
| push unread arguments as placeholders | not reported | 10% fewer | 5.5% fewer | 1.6% fewer | about 3% fewer |

*Arena Mathlib export, `slean check`, as reported in slean's fast-kernel specification.*

One extension failed. The same placeholder for the lambdas a beta step binds, in `apply`, saved 0.6% of the evaluation misses for 0.9% more instructions, so the specification rejects it.

## Lambda types without repeated inference

A lambda's type is itself a closure-like value, `PiTyped`: a Pi whose codomain is the type of the lambda's body, inferred for each argument. That keeps types lazy, but it has a quadratic case.

Consider a ladder of nested beta redexes, `(fun x₁ => … (fun xₙ => x₁ + … + xₙ) 0 …) 0`. Each lambda is checked once with a free variable for its binder. Where the lambda is applied, its `PiTyped` type infers the body again with the argument, and that inference walks every redex below it.

The fix keeps what the first check found. When the body's type, inferred under the free variable, mentions no free variable, it is the type for every argument:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/infer.rs, abridged (comment omitted)
                if let Some(bt) = body_ty
                    && !self.open(bt)
                {
                    self.pi_typed_ty.insert(p.0, bt);
                }
```

The specification requires the kernel to check a ladder of `n` redexes with `O(n)` inferences. The arena's `perf/beta-ladder` test is that ladder.

The second requirement on the same list concerns `let`. The kernel checks a `let` body with the variable free and bound to its value, as Lean's kernel does, rather than with the value substituted.

The difference shows in the arena's `perf/let-fold`, which compares `d + 0` with `Nat.add d 0` for an expensive `d`. With the value substituted, both sides are closed, so lazy delta reduction folds the arithmetic by computing `d`. With `d` free, the arithmetic is never folded, and unfolding `HAdd.hAdd` settles the comparison without evaluating `d` at all.

## Structure eta for proofs before iota reduction

A recursor reduces when its *major premise*, the value it eliminates, is a constructor application. Stock Lean v4.36.0 first reduces the major premise to weak head normal form, and only then, for a structure that is not a proposition, eta-expands it:

```cpp
// Lean 4 (stock): src/kernel/inductive.h, inductive_reduce_rec, abridged
    expr major     = rec_args[major_idx];
    if (rec_val.is_k()) {
        major = to_cnstr_when_K(env, rec_val, major, whnf, infer_type, is_def_eq);
    }
    major = whnf(major);
    if (is_nat_lit(major))
        major = nat_lit_to_constructor(major);
    …
    else
        major = to_cnstr_when_structure(env, rec_val.get_major_induct(), major, whnf, infer_type, is_prop);
```

The order matters for proofs that have no weak head normal form at all. The arena's `corner-cases/eta-struct-major-and-no-whnf` builds one from Coquand's paradox and asks the kernel to reduce `And.rec (fun _ _ => 1) h` for it. Reducing `h` first never terminates, in Lean v4.36.0 and in slean's exact kernel, which keeps v4.36.0's order.

Proof irrelevance offers a way out. Any proof `h` of `a ∧ b` is equal to `⟨h.1, h.2⟩`, so the recursor may reduce on that expansion without looking at `h` at all. Lean's pull request 15351, after v4.36.0, moves structure eta before the `whnf`.

> **Figure 6.10 — Structure eta on a proof before `And.rec` reduces** *(static)*
>
> - **Concept:** expanding the major premise first lets the recursor reduce without normalizing the proof.
> - **Content:** left, Lean v4.36.0's order, which slean's exact kernel keeps: `And.rec f h`, an arrow `whnf h` into a loop drawn in rust that never exits. Right, the order inside `slean-kernel`: `And.rec f h`, an arrow "structure eta" to `And.rec f ⟨h.1, h.2⟩`, an arrow "iota" to `f h.1 h.2`.
> - **Caption:** Eta first turns a reduction that never ends into two steps.
> - **By hand:** `And` has 2 fields, so `f` receives 2 projections of `h`.

The two algorithms inside `slean-kernel`, the evaluator and its term-store reference checker, expand first, as pull request 15351 does. The evaluator also extends the rule to a proposition whose recursor eliminates into every universe, because its fields are then proofs:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/whnf.rs, ctor_when_structure, abridged
        let large = match self.decl(induct) {
            Some(ConstantInfo::Induct(v)) => r.cval.level_params.len() > v.cval.level_params.len(),
            _ => false,
        };
        …
        if !large && self.is_prop(e_type)? {
            return Ok(e);
        }
```

`And.rec` has one more universe parameter than `And`, its motive's universe, so `And` qualifies. `Exists.rec` eliminates only into `Prop`, so an `Exists` proof is not expanded: projecting its data field out of a proof would not be a term.

The arena accepts either verdict on this test and on its sibling `eta-struct-major-and`, which `slean check` accepts. Stock Lean v4.36.0 times out on the first.

## Limits of the evaluator

- **Lossy caches.** The direct-mapped caches overwrite entries. A lost entry is recomputed, and hash-consing turns the recomputation into the same value id, so a loss costs time, never a different answer.
- **No trimming past range 63.** Terms whose support is unknown keep whole evaluation environments and share less.
- **Values last one session.** At a declaration boundary, once its values or its local expressions number more than 2¹⁸, a worker starts a new session and drops its values, with everything learned about them (the third deep dive).
- **Arguments are evaluated eagerly.** A design in which every argument is a lazy thunk, forced where it is inspected, was prototyped: on the Mathlib export it ran 50% more instructions and 44% more cycles. Hash-consed evaluated arguments hit the caches too often for thunks to pay.
- **No structural comparison of values.** Comparing two values field by field before reducing either measured slower on Mathlib, as the backbone's design alternatives note. Two applications of the same definition instead compare their arguments within a step budget before either side unfolds.

## Sources

- slean:
  - [crates/slean-kernel/src/nbe/value.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/value.rs): tags, the 20-byte value node, memos and evaluation-environment nodes.
  - [crates/slean-kernel/src/nbe/eval.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/eval.rs): `eval_node`, `apply`, `inst` and `reads_binder`.
  - [crates/slean-kernel/src/nbe/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/mod.rs): evaluation environments, frames, `trim`, `support` and canonical free variables.
  - [crates/slean-kernel/src/nbe/infer.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/infer.rs): `infer_app`, `check_lam`, `PiTyped` types and the `let` rule.
  - [crates/slean-kernel/src/nbe/conv.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/conv.rs): `def_eq_binding` and argument comparison.
  - [crates/slean-kernel/src/nbe/whnf.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/whnf.rs): `reduce_ind_rec` and `ctor_when_structure`.
  - [crates/slean-kernel/src/tc.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/tc.rs): the term-store reference checker's recursor reduction, structure eta first.
  - [crates/slean-kernel-lean/src/inductive.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/inductive.rs): the exact kernel's `inductive_reduce_rec`, in Lean v4.36.0's order.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): exact supports, the linear beta ladder and the `let` rule, Pi chains and placeholders with their measurements, and structure eta for proofs.
  - [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): the lazy-argument prototype and its cost.
  - [crates/slean-kcheck/tests/data/eta-struct-major-and-no-whnf.ndjson](https://github.com/vjeux/slean/blob/main/crates/slean-kcheck/tests/data/eta-struct-major-and-no-whnf.ndjson): the arena's export of the proof without a weak head normal form.
- Lean 4 v4.36.0:
  - [src/kernel/type_checker.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp): `infer_app`.
  - [src/kernel/inductive.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/inductive.h): `inductive_reduce_rec` and `to_cnstr_when_structure`.
  - [leanprover/lean4 pull request 15351](https://github.com/leanprover/lean4/pull/15351): eta-expanding recursor majors before `whnf`.
- Projects and papers:
  - [leanprover/lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena): the `perf` and `corner-cases` tests.
  - [sdiehl/nano-lean](https://github.com/sdiehl/nano-lean) and [jasisz/gruszka](https://github.com/jasisz/gruszka), whose documented designs the evaluator follows.
  - Ulrich Berger and Helmut Schwichtenberg, [*An inverse of the evaluation functional for typed λ-calculus*](https://www.math.lmu.de/~schwicht/papers/lics91/paper.pdf), LICS 1991.
