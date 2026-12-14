# Chapter 6 — Kernel checking and normalization

*The trusted core: Lean's kernel, slean's exact copy of it, and a second kernel that evaluates*

This chapter covers the last stage a declaration passes before it joins an environment. The input is a fully elaborated declaration: one the elaborator has built (Chapters 4 and 5), or, for the external checkers, one read back from an `.olean` file (Chapter 8) or an export file. Ordinary imports do not check stored declarations again. The output is a verdict and, for an accepted declaration, an environment that contains it. This stage is the only one the rest of the system trusts.

## Checking `theorem two : 1 + 1 = 2`

```lean
-- Lean source
theorem two : 1 + 1 = 2 := rfl
```

By the time the kernel sees this theorem, the elaborator has filled in every argument the source leaves implicit. Stock Lean v4.36.0 prints the result with `set_option pp.all true`:

```
-- Lean 4 (stock) output: `#print two` under `pp.all`, abridged
@[defeq] theorem two : @Eq.{1} Nat
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
  (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) :=
@rfl.{1} Nat
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) …)
```

Every operation is now explicit. `HAdd.hAdd` is the addition behind `+`, `instHAdd Nat instAddNat` is the instance that says how natural numbers add, and `OfNat.ofNat Nat 2 _` is the numeral `2`. The `.{1}` and `.{0}` are universe levels. The value, `@rfl Nat (1 + 1)`, is reflexivity: a proof that `1 + 1` equals itself.

The kernel's job is to confirm that the value has the declared type. It infers the type of `@rfl Nat (1 + 1)`, which is `Eq Nat (1 + 1) (1 + 1)`, and compares it with the declared `Eq Nat (1 + 1) 2`.

The heads agree, and so do the first two arguments. The last ones, `1 + 1` and `2`, are different terms. The kernel must decide whether they are *definitionally equal*: whether its conversion rules relate them. Those rules are computation, unfolding definitions and reducing applications and recursors, together with rules such as proof irrelevance and eta.

> **Figure 6.1 — Reductions in the kernel check of `two`** *(static)*
>
> - **Concept:** both sides of `1 + 1 =?= 2` reduce to the literal `2`; the addition is computed, not unfolded.
> - **Content:** two columns. Left: `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) 1 1`; an arrow labelled `HAdd.hAdd`, `instHAdd`, `Add.add`, `instAddNat`; `Nat.add 1 1` with its arguments still `OfNat.ofNat Nat 1 (instOfNatNat 1)`; an arrow labelled `OfNat.ofNat`, `instOfNatNat`; `Nat.add (nat_lit 1) (nat_lit 1)`; an arrow labelled `reduce_nat`; `nat_lit 2`. Right: `OfNat.ofNat Nat 2 (instOfNatNat 2)`; an arrow labelled `OfNat.ofNat`, `instOfNatNat`; `nat_lit 2`. A side box: `outParam`, unfolded once while an argument's type is checked against `HAdd`'s parameter type `outParam (Type w)`.
> - **Caption:** The kernel unfolds seven declarations and computes one addition.
> - **By hand:** 4 + 2 + 2 + 1 = 9 unfoldings, the total Lean's diagnostics report.

With `set_option diagnostics true`, Lean reports what its kernel unfolded for this theorem: seven declarations, nine unfoldings in all. `OfNat.ofNat` and `instOfNatNat` are unfolded twice each, and `HAdd.hAdd`, `instHAdd`, `Add.add`, `instAddNat` and `outParam` once each.

The addition itself is never unfolded. Once the left side has become `Nat.add` applied to two literals, the kernel computes the sum with the runtime's arbitrary-precision numbers.

Proofs by computation make the kernel do much more:

```lean
-- Lean source
theorem small_squares : ∀ n, n < 10 → n * n < 100 := by decide
```

The `decide` tactic produces the proof term `of_decide_eq_true (id (Eq.refl true))`. It asserts that a Boolean decision procedure for the statement returns `true`, so checking it means running the procedure. The kernel must reduce `Decidable.decide (∀ n, n < 10 → n * n < 100)` all the way to `true`.

For these ten cases, Lean's diagnostics report 25 declarations unfolded 219 times, among them `Nat.rec` 22 times and `Decidable.rec` 20 times. A `decide` proof over a larger finite structure runs the same kind of procedure over every case, inside the kernel, by rewriting terms.

## The de Bruijn criterion

A proof assistant is a large program. Lean's parser, elaborator, type class resolution, `simp`, `grind` and compiler run to hundreds of thousands of lines, and any of them can have bugs.

None of them is trusted. Every declaration they produce goes to the *kernel*, a small type checker that checks it again from scratch. A bug elsewhere can produce a term the kernel rejects, or a confusing error. It cannot make the kernel accept a declaration whose proof is not valid, relative to the axioms and the imported environment the kernel trusts.

This arrangement is the *de Bruijn criterion*: a system's correctness should rest on a checker small enough for a person to audit (Barendregt and Wiedijk, 2005). Lean's kernel is about 7,600 lines of C++ in `src/kernel`, headers included.

There are two ways to build such a core. The LCF tradition, followed by HOL4, HOL Light and Isabelle, makes theorems the values of an abstract type that only the inference rules can construct. No proof object needs to be stored.

Lean, like Rocq and Agda, stores *proof terms* instead. A proposition is a type and a proof is a term of that type, so checking a proof is type checking. A whole library can therefore be checked again long after the tactics that built it have run, which the second half of this chapter relies on.

## Terms, de Bruijn indices and substitution

Inside the kernel a term is an `Expr`, whose twelve constructors Chapter 4 introduces. Bound variables are *de Bruijn indices*: `#i` refers to the binder `i` levels out. The term `fun x => fun y => x` is stored as `fun x => fun y => #1`, and the names survive only as annotations.

To check the body of a binder, the kernel replaces that binder's index with a fresh *free variable*, a local with a name and a type in a local context. This replacement is `instantiate`. Removing binders also lowers the indices of variables bound further out, by the number of binders removed:

```cpp
// Lean 4 (stock): src/kernel/instantiate.cpp, abridged
    return replace(a, [=](expr const & m, unsigned offset) -> optional<expr> {
            unsigned s1 = s + offset;
            …
            if (s1 >= get_loose_bvar_range(m))
                return some_expr(m); // expression m does not contain loose bound variables with idx >= s1
            if (is_bvar(m)) {
                nat const & vidx = bvar_idx(m);
                if (vidx >= s1) {
                    …
                        return some_expr(lift_loose_bvars(subst[vidx.get_small_value() - s1], offset));
                    } else {
                        return some_expr(mk_bvar(vidx - nat(n)));
                    …
```

`replace` walks the term. Each `Expr` caches its *loose bound variable range*, one more than the largest index that escapes it. A subterm whose range shows that no affected index occurs in it is returned unchanged; every node on a path from the root to an occurrence is rebuilt.

> **Figure 6.2 — Nodes rebuilt by `instantiate`** *(static)*
>
> - **Concept:** substitution copies every node between the root and each occurrence, and shares the rest.
> - **Content:** left, the body `f #0 (g #0)` as a tree: an `app` root over `app(f, #0)` and `app(g, #0)`. Right, the result of instantiating `#0` with a closed term `a`: three new `app` nodes in rust, with `f`, `g` and `a` drawn once and pointed at from both trees.
> - **Caption:** Substituting a closed term for one variable that occurs twice rebuilds three nodes.
> - **By hand:** the root plus the two applications that contain `#0`: 3 new nodes.

The cached range lives in a 64-bit field that every `Expr` carries, `Expr.Data`. In Lean v4.36.0, bits 0–31 hold a hash, bits 32–39 an approximate depth, bits 40–43 four flags, and bits 44–63 the range. The flags record free variables, expression metavariables, universe metavariables and universe parameters.

## Type inference in `infer_type_core`

Here is the kernel's central function in stock Lean:

```cpp
// Lean 4 (stock): src/kernel/type_checker.cpp, abridged
expr type_checker::infer_type_core(expr const & e, bool infer_only) {
    …
    check_system("type checker", /* do_check_interrupted */ true);
    auto it = m_st->m_infer_type[infer_only].find(e);
    if (it != m_st->m_infer_type[infer_only].end())
        return it->second;
    expr r;
    switch (e.kind()) {
    …
    case expr_kind::App:      r = infer_app(e, infer_only);            break;
    …
    }
    m_st->m_infer_type[infer_only].insert(mk_pair(e, r));
    return r;
```

The flag `infer_only` selects between two jobs. With `false`, the kernel *checks* the term while computing its type. With `true`, it trusts that the term is well typed and only computes the type, which is cheaper. Each mode has its own cache, keyed by the term and compared structurally.

Checking an application `f a` shows the pattern:

1. Infer the type of `f`, and reduce it until it is a function type `(x : A) → B`.
2. Infer the type of `a`, and require it to be definitionally equal to `A`.
3. Return `B` with `a` substituted for `x`, which is one more `instantiate`.

A lambda is checked by opening its whole chain of binders as free variables. Each binder's domain is instantiated with the free variables opened before it, and the innermost body once; its type is then abstracted back into a function type.

## Weak head normal forms: `whnf_core` and `whnf`

Comparing terms requires computing with them. The kernel computes *weak head normal forms*: it rewrites a term until its outermost shape can no longer change, and leaves the arguments alone.

`whnf_core` applies the rules that unfold no definition:

- *beta*: `(fun x => b) a` becomes `b` with `a` for `x`;
- *zeta*: `let x := v; b` becomes `b` with `v` for `x`;
- *iota*: a recursor applied to a constructor takes the matching computation rule;
- *projection*: `⟨a, b⟩.1` becomes `a`.

`whnf` adds *delta*, the unfolding of definitions, and arithmetic on literals:

```cpp
// Lean 4 (stock): src/kernel/type_checker.cpp, abridged
    expr t = e;
    while (true) {
        expr t1 = whnf_core(t);
        if (auto v = reduce_nat(t1)) {
            m_st->m_whnf.insert(mk_pair(e, *v));
            return *v;
        } else if (auto next_t = unfold_definition(t1)) {
            t = *next_t;
        } else {
            auto r = t1;
            m_st->m_whnf.insert(mk_pair(e, r));
            return r;
        }
    }
```

`reduce_nat` recognizes fifteen operations on natural-number literals: `Nat.succ`, `add`, `sub`, `mul`, `pow`, `gcd`, `mod`, `div`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft` and `shiftRight`. When both arguments reduce to literals, it computes the answer with the runtime's big numbers. Those use GMP under Lean's default build option `USE_GMP`.

That is why `1 + 1` costs one addition rather than a walk through the unary definition of `Nat.add`. A size check refuses any result larger than `LEAN_NAT_MAX_SIZE` allows.

## Definitional equality in `is_def_eq_core`

`is_def_eq` is where the kernel spends most of its time. Its strategy is to try cheap tests first and to unfold as little as possible.

> **Figure 6.3 — The order of tests in `is_def_eq_core`** *(static)*
>
> - **Concept:** a comparison tries cheap, decisive tests before it unfolds anything.
> - **Content:** a vertical chain of boxes, each with an exit arrow: `quick_is_def_eq` (identical terms, a cached success, binders, sorts, literals); the `Bool.true` case; `whnf_core` of both sides; proof irrelevance; `lazy_delta_reduction`; same constant, same free variable, same projection; `whnf_core` again with projections reduced by `whnf`, restarting if anything changed; `is_def_eq_app`; eta; structure eta; string-literal expansion; unit-like types; then `false`.
> - **Caption:** Any test can settle the comparison and end the chain.
> - **By hand:** 12 boxes from `quick_is_def_eq` to unit-like types.

The `Bool.true` case is the path of `decide`: when one side is `Bool.true` and the other has no free variables, the kernel reduces the other side with `whnf` and accepts if the result is `Bool.true`. A comment in the source names its purpose: "This code path is taken in particular when using the `decide` tactic, which produces proof terms of the form `Eq.refl true : decide p = true`."

*Proof irrelevance* makes any two proofs of the same proposition equal, whatever they contain. The kernel infers the type of one side; when that type is a proposition, it compares the two types instead of the two proofs.

*Lazy delta reduction* unfolds one definition at a time. Each definition carries `ReducibilityHints`: opaque, an abbreviation, or regular with a *height*, one more than the greatest height among the definitions its body mentions.

When both sides are applications of definitions, the kernel unfolds the one with the greater height first, because it is further from the other. When both are the same regular definition, it first compares the arguments. Equal arguments settle the question without any unfolding, and a failure is cached so it is not tried again.

The last tests handle extensionality. *Eta* makes `fun x => f x` equal to `f` when `x` does not occur in `f`. *Structure eta* makes `⟨p.1, p.2⟩` equal to `p` for a structure that is not recursive. *Unit-like* types are structures without fields, whose values are all equal.

> **Core invariant:** `is_def_eq` may answer `false` for two terms that are equal, but it never answers `true` for two that are not. It is sound and incomplete.

The header of the type checker draws a consequence for the caches, which are plain sets of pairs:

```cpp
// Lean 4 (stock): src/kernel/type_checker.h
        /* Positive and negative caches for `is_def_eq`. Since kernel expressions contain no
           metavariables and free variables are globally unique with fixed types, the result of
           `is_def_eq` is a function of its two arguments, so both results can be cached and shared
           across calls. We intentionally use plain pair sets (not an equivalence-closure/union-find
           structure): `is_def_eq` is a sound but incomplete semi-decision procedure and is therefore
           not transitive, so taking a transitive closure of successful pairs would make its result
           depend on evaluation order. */
```

## Inductive types, quotients and resource limits

Inductive types are declared in blocks. For each block the kernel checks the constructors, including strict positivity and universe levels, and generates the recursors and their computation rules itself. A stored recursor is never trusted: `replay` compares it with the one the kernel generates.

Quotients are four constants that the kernel declares itself: `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`. They come with one extra reduction rule: `Quot.lift f h (Quot.mk r a)` reduces to `f a`.

Every call to `infer_type_core`, `whnf_core` and `is_def_eq_core` runs `check_system`. It checks the stack, the memory and the cancellation token. It also adds one to a thread-local counter that this book calls the *tick* count, which is separate from Chapter 1's allocation heartbeats.

When the tick count passes `maxHeartbeats` times 1,000, the check fails with a *deterministic timeout*; setting `maxHeartbeats` to 0 removes the limit. Recursion is bounded too: the kernel may nest 16 times as deep as `maxRecDepth` allows.

A check's outcome is therefore more than accept or reject. It can be a timeout at one particular tick, and Lean's tests and real files depend on exactly where that happens.

## `leanchecker`, lean4export and the Lean Kernel Arena

Lean ships a tool for checking declarations outside the elaborator. `leanchecker` sends the constants stored in `.olean` files to the kernel again through `replay`.

By default it replays each target module's own constants into the environment of its imports, with one task per module. With `--fresh`, it replays every constant of one module's whole import closure into an empty environment, on one thread. Its documentation is modest about what this achieves: "This is not an external verifier, simply a tool to detect 'environment hacking'."

The *lean4export* format serves checkers written in other languages. It writes declarations as newline-delimited JSON, where each line defines one object by an id and refers only to objects defined on earlier lines:

```
-- lean4export output, first lines: slean crates/slean-kcheck/tests/data/eta-struct-major-and.ndjson
{"in":1,"str":{"pre":0,"str":"And"}}
{"in":2,"str":{"pre":0,"str":"a"}}
{"ie":0,"sort":0}
{"in":3,"str":{"pre":0,"str":"b"}}
{"forallE":{"binderInfo":"default","body":0,"name":3,"type":0},"ie":1}
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":0},"ie":2}
```

The keys `in`, `il` and `ie` number names, universe levels and expressions. Expression 0 is `Prop`, written `sort 0`. Expression 1 is `(b : Prop) → Prop`, and expression 2 is `(a : Prop) → (b : Prop) → Prop`, the type of `And`.

The *Lean Kernel Arena* collects such exports and runs independent kernels on them. Its corpus, as slean's specification runs it, has 272 tests with expected verdicts, plus an export of all of Mathlib. Its entrants include nano-lean, a small parallel checker, and Gruszka, a Rust kernel based on normalization by evaluation.

## Design alternatives for a kernel

**Substitution with caches.** Lean's kernel follows the typing rules closely: instantiate, infer, compare, with caches keyed by terms. Its cost is the copying of Figure 6.2, repeated at every binder and every beta step. Its caches compare keys structurally, so a freshly copied term still hits, but a hit on a copy pays for a structural comparison.

**Normalization by evaluation.** A term is *evaluated* in an *evaluation environment*, a list of values for its loose indices. A lambda evaluates to a *closure*: its body paired with the evaluation environment it was evaluated in, as a runtime closure pairs code with the arguments already supplied. Applying a closure pushes the argument onto that evaluation environment and evaluates the body, and nothing is copied (Berger and Schwichtenberg, 1991).

Two closures are compared by applying both to the same fresh variable. A value is *read back* into a term only when a term is needed. nano-lean and Gruszka check this way.

**Abstract machines and compilation.** The Krivine machine evaluates with closures and an argument stack (Krivine, 2007). Rocq's `vm_compute` compiles terms to a bytecode machine (Grégoire and Leroy, 2002), and `native_compute` compiles them to machine code (Boespflug, Dénès and Grégoire, 2011). Both make the compiler part of what must be trusted.

**Hash-consing.** If every term is built through a table that returns the existing copy of an equal term, structural equality becomes a comparison of identifiers. Caches keyed by those identifiers then hit for every route to the same term (Filliâtre and Conchon, 2006).

**Parallel checking.** Declarations depend on earlier ones, so a file checks fastest when independent declarations run at the same time. Lean's own design for this, pull request 16343, is not part of v4.36.0. It checks against an environment in which earlier declarations are added unchecked and theorems stand as axioms.

Each obvious shortcut fails for a measured or a semantic reason:

- **A faster substitution kernel.** slean's specification rejects further optimizing a transcription of Lean's kernel, because its instantiation copies exactly the terms that evaluation shares.
- **Checking against unchecked predecessors.** slean's specification records why pull request 16343's approach changes outcomes. A theorem that uses a rejected declaration no longer becomes an axiom, helpers created inside a theorem's proof are not visible to later declarations, and the v4.36 kernel does unfold theorems.
- **Structural comparison of values first.** Lean's `quick_is_def_eq` begins with a structural `==`. In an evaluation-based kernel, a structural comparison limited to heads that do not unfold made the `core-bv-decide` and `core-wf-recursion` exports about 4% faster and the Mathlib export about 2.5% slower: most of its work goes into pairs that turn out different.

slean computes checks ahead of time instead of weakening the environment, and keeps a result only when everything it read is identical. The fifth deep dive describes that design.

## The exact kernel and the evaluation-based kernel in slean

slean has two kernel crates, because its clients need different things.

The **exact kernel**, `slean-kernel-lean`, is a line-by-line Rust rendering of Lean v4.36.0's `src/kernel` over Lean's own objects. It counts ticks at the same `check_system` points, raises the same recursion errors and throws the same exceptions with the same messages. It is required to allocate the Lean objects Lean's kernel allocates, so commands report Lean's heartbeats wherever Lean's own count is stable from run to run.

The exact kernel serves the elaborator by default: `addDecl`, `Kernel.whnf` and `Kernel.isDefEq`. A file that times out in Lean must time out in slean at the same tick, so this kernel matches Lean's observable counters, not only its verdicts. Where it saves work, as a reused speculative check does, it still charges what the check would have cost.

The **evaluation-based kernel** lives in a separate crate, `slean-kernel`. It checks declarations by normalization by evaluation over slean's own hash-consed term store, and its answer has three values: accept, reject, or *decline*. A decline means that it formed no verdict: it reached a resource limit, met a case it does not handle, or lacked proof content it was not given.

> **Core invariant:** a decline is never a verdict. A declined declaration either goes to another checker or is reported as declined, never as accepted or rejected.

The same crate holds a second algorithm, a *reference checker*: Lean's algorithm transcribed onto slean's term store. Inductive blocks, the quotient package and unsafe or partial definitions go to it, and it hands the term checks inside an inductive block back to the evaluator.

Each entry point combines these pieces in its own way:

- **`slean check`**, on exports and `.olean` closures: parallel workers run the evaluator. A declaration it declines goes to the term-store reference checker in the same worker, except one declined for a saturated range, which is reported as declined.
- **`addDecl` under `SLEAN_KERNEL=nbe`**: the evaluator's acceptance adds the declaration. A decline or an unsupported case goes to the exact kernel, and a rejection is shown to the exact kernel, whose own rejection is reported when it agrees.
- **`leanchecker` under `SLEAN_KERNEL=nbe`**: the evaluator checks the whole run in bulk, and anything short of full acceptance replays the run on the exact kernel.

> **Figure 6.4 — Kernel routing under `SLEAN_KERNEL=nbe`** *(interactive)*
>
> - **Concept:** the switch sends `addDecl` and `leanchecker` to the evaluation-based kernel first, and each entry point keeps its own fallback.
> - **Initial state:** three entry points on the left (`addDecl` from the elaborator, `leanchecker`, `slean check`) and three checkers on the right: the exact kernel, and the evaluator and the term-store reference checker inside `slean-kernel`. Default routes: `addDecl` and `leanchecker` to the exact kernel; `slean check` to the evaluator, with a dashed arrow from the evaluator to the term-store reference checker labelled "decline".
> - **Control:** one toggle, `SLEAN_KERNEL=nbe`. It swings `addDecl` and `leanchecker` to the evaluator and draws their own fallbacks: from `addDecl`, "decline or unsupported" and "rejection, to confirm" to the exact kernel; from `leanchecker`, "anything but full acceptance" to a replay on the exact kernel.
> - **Caption:** The switch changes which checker answers first; each entry point keeps its own fallback.
> - **By hand:** with the toggle on, 3 of 3 entry points reach the evaluator first, through 3 different fallbacks.

A second switch, `SLEAN_FAST_KERNEL_CHECK=1`, runs both kernels on every declaration the elaborator adds. The exact kernel decides. This *differential mode* logs any declaration that one kernel accepts and the other rejects; resource outcomes such as the exact kernel's timeouts are not compared.

Using the faster kernel moves trust rather than removing it. Its soundness rests on four parts the exact kernel does not have:

1. the hash-consing of the term store, where equal ids must mean equal terms;
2. the support masks that trim closures (the first and second deep dives);
3. the table of constant orders that guards parallel workers (the third);
4. the readers and decoders that build its store from exports, `.olean` files and live Lean objects (the fourth, fifth and sixth).

## The deep dives in this chapter

1. **[Hash-consed expression nodes and support masks](01-expr-node.md)**: the 24-byte `ExprNode`, its 32-bit ids, and the mask of loose variables that every node keeps.
2. **[Normalization by evaluation with trimmed closures](02-nbe-support-masks.md)**: values, evaluation environments and closures; closures trimmed to the variables they read; function types instantiated without closures; structure eta for proofs.
3. **[Parallel work stealing, sessions and forward-reference resets](03-parallel-sessions.md)**: how workers split a library, when a worker starts a new session, and when it must forget what it learned.
4. **[Linear-probing hash-consing tables and NDJSON parsing](04-idtable-ndjson.md)**: the tables that hash-cons values and evaluation environments, and the reader that turns an export into a store.
5. **[Speculative kernel checks and the evaluation-based kernel on `addDecl`](05-speculative-checks.md)**: checking ahead of the elaborator, reusing only identical answers, and putting the fast kernel behind `addDecl`.
6. **[Bulk verification in `leanchecker` with the evaluation-based kernel](06-leanchecker.md)**: decoding an import closure once, checking it in parallel, and the conditions under which that answer is Lean's.

## Sources

- Lean 4 v4.36.0:
  - [src/kernel/type_checker.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp): `infer_type_core`, `infer_app`, `whnf_core`, `whnf`, `reduce_nat`, `is_def_eq_core`, `lazy_delta_reduction_step`.
  - [src/kernel/type_checker.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.h): the caches of a check.
  - [src/kernel/instantiate.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/instantiate.cpp) and [src/kernel/replace_fn.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/replace_fn.cpp): substitution.
  - [src/kernel/declaration.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/declaration.cpp): `compare` on reducibility hints.
  - [src/kernel/inductive.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/inductive.h) and [src/kernel/quot.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/quot.cpp): recursor reduction and the quotient package.
  - [src/runtime/interrupt.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/interrupt.cpp): `check_system`, the tick count and the recursion factor of 16.
  - [src/kernel/expr.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr.cpp) and [src/Lean/Expr.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean): the layout of `Expr.Data`.
  - [src/LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean) and [src/Lean/Replay.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean): `leanchecker` and `replay`.
  - [src/CMakeLists.txt](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt): the `USE_GMP` option.
  - [leanprover/lean4 pull request 16343](https://github.com/leanprover/lean4/pull/16343): parallel kernel checking, after v4.36.0.
- slean:
  - [specs/013-exact-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/013-exact-kernel/spec.md): the exact kernel, and speculation chosen over unchecked predecessors.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): the evaluation-based kernel, verdicts and declines, the arena corpus, and the rejected substitution and structural-comparison designs.
  - [crates/slean-kernel/src/nbe/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/mod.rs) and [crates/slean-kernel/src/nbe/decl.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/decl.rs): the evaluation-based checker and the declarations it hands to the reference checker.
  - [crates/slean-kernel-lean/src/nbe_bridge.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/nbe_bridge.rs): `SLEAN_KERNEL=nbe` and the differential mode.
  - [crates/slean-kcheck/tests/data/eta-struct-major-and.ndjson](https://github.com/vjeux/slean/blob/main/crates/slean-kcheck/tests/data/eta-struct-major-and.ndjson): the export lines quoted above.
  - The bridge and the differential mode: [c93c58874](https://github.com/vjeux/slean/commit/c93c58874) and [b3a51d1c4](https://github.com/vjeux/slean/commit/b3a51d1c4).
- Projects:
  - [leanprover/lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena).
  - [leanprover/lean4export](https://github.com/leanprover/lean4export).
  - [sdiehl/nano-lean](https://github.com/sdiehl/nano-lean) and [jasisz/gruszka](https://github.com/jasisz/gruszka).
- Papers:
  - Henk Barendregt and Freek Wiedijk, [*The challenge of computer mathematics*](https://www.cs.ru.nl/~freek/pubs/rspaper.pdf), 2005.
  - Ulrich Berger and Helmut Schwichtenberg, [*An inverse of the evaluation functional for typed λ-calculus*](https://www.math.lmu.de/~schwicht/papers/lics91/paper.pdf), LICS 1991.
  - Jean-Louis Krivine, [*A call-by-name lambda-calculus machine*](https://api.crossref.org/works/10.1007/s10990-007-9018-9), Higher-Order and Symbolic Computation 20(3):199–207, 2007; DOI 10.1007/s10990-007-9018-9, linked to its Crossref bibliographic record.
  - Benjamin Grégoire and Xavier Leroy, [*A compiled implementation of strong reduction*](https://xavierleroy.org/publi/strong-reduction.pdf), ICFP 2002.
  - Mathieu Boespflug, Maxime Dénès and Benjamin Grégoire, [*Full reduction at full throttle*](https://api.crossref.org/works/10.1007/978-3-642-25379-9_26), Certified Programs and Proofs (CPP 2011), LNCS, 362–377; DOI 10.1007/978-3-642-25379-9_26, linked to its Crossref bibliographic record.
  - Jean-Christophe Filliâtre and Sylvain Conchon, *Type-safe modular hash-consing*, ML Workshop 2006; the authors' library: [backtracking/ocaml-hashcons](https://github.com/backtracking/ocaml-hashcons).
  - Leonardo de Moura and Sebastian Ullrich, [*The Lean 4 theorem prover and programming language*](https://lean-lang.org/papers/lean4.pdf), CADE 2021.
