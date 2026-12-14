# Borrowed terms on the definitional-equality path

*Chapter 4, deep dive 2. Status: on.*

`isDefEq`, `whnf` and the discrimination tree are the elaborator's innermost loops: a `simp` call can run them millions of times. Most of these calls only read their terms, and compiled Lean knows it. Its borrow inference marks such parameters as borrowed, so a call passes a pointer and no reference count changes ([Chapter 1](../01-objects/index.md#owned-and-borrowed-parameters-and-reset-and-reuse)).

Rust code that takes the same terms as owned values creates an extra owner whenever the caller keeps its own reference, and pays a reference-count increment and decrement for it. On a term whose count is multi-threaded, because it is shared between threads, each of those is an atomic instruction; a persistent term's count is never written at all. This article covers where those costs sit on the definitional-equality path, what removing them gains, and the one rule that limits how far the removal may go.

## The cost of an owned argument

A function that receives a term owned must release it, or pass it on. A caller that still needs the term must therefore retain it first:

```rust
// Illustrative: the same query, owned and borrowed
let r = is_offset(e.clone());   // retain e, then is_offset releases it
let r = is_offset_ref(&e);      // no count changes
```

The retain and release cost little once, but they sit on every step of every unification. Each one also writes the term's header, so for an argument with a multi-threaded count, every call writes a cache line that other cores read.

## Where the elaborator reads without keeping

The changes fall into four groups.

1. **Queries over a term's shape.** Recognizing a numeral (`isOffset?`, `evalNat`), the quick structural cases of `isDefEq`, the heads of two applications being compared, and `whnfCore`'s head and its `match` reduction all read the term and keep nothing. They take it borrowed.
2. **Partial references.** When `isDefEq` compares the arguments of two applications, only the arguments it actually compares get a reference; the rest are read in place.
3. **Lookups that built results.** `LocalContext.find?` returns an `Option LocalDecl`. Read through the compiled accessor, each call took the context and the identifier owned and allocated the `Option`. slean reads the declaration in place:

    ```rust
    // slean (Rust): crates/slean-meta/src/meta_basic.rs, lctx_find
    pub fn lctx_find<'l>(
        lctx: &'l lean_types::lean::local_context::LocalContext,
        id: &FVarId,
    ) -> Option<&'l LocalDecl> {
        use lean_containers::PersistentHashMapExt as _;
        use lean_types::lean::local_context::LocalContextApi as _;
        lctx.fvar_id_to_decl().find(id)
    }
    ```

    The borrowed reference lives as long as the context, so no count changes and nothing is allocated. Free-variable declarations, `whnf`'s handling of free variables and type inference for free variables all read through it.
4. **Checks moved ahead of work.** `whnf` records each unfolded constant for diagnostics, and building the record cloned the constant's name. The name is now cloned only when diagnostics are enabled, which is the test the recording function makes anyway.

## Measured effect

| Benchmark | Before | After |
|---|---|---|
| core/simp | 120.08 G | 106.94 G (−10.9%) |
| core/structures | 106.84 G | 97.88 G (−8.4%) |
| core/grind | 57.81 G | 55.39 G (−4.2%) |
| core/deriving | 131.67 G | 129.32 G (−1.8%) |

*User-mode instructions, fewest of five interleaved rounds, same machine. The measured change is a bundle: besides the four groups above, it replaced several calls into compiled code with direct calls and moved a few other functions to Rust, so the numbers are not the effect of borrowing alone.*

The largest gain is on core/simp, which matches lemma left-hand sides against subterms through the discrimination tree and `isDefEq`.

Removing the allocated `Option` results has a side effect. Each allocation that compiled Lean makes costs a heartbeat ([Chapter 1](../01-objects/index.md#heartbeat-accounting)), so a lookup that no longer allocates lowers slean's heartbeat counts below stock Lean's. Matching stock Lean's heartbeat counts exactly is deferred work for slean, and these changes widen that gap slightly.

## Unchanged subterms in the replacement cache

The kernel's term replacement, `replace_rec_fn`, caches its answer for every shared subterm, keyed by the subterm's address and the binder offset. Instantiating bound variables, abstracting free variables and shifting loose indices all run on it.

For these operations, most visited subterms are leaves that come back unchanged: a constant, a sort, or any subterm with no loose bound variable at or above the offset. Each such subterm still cost a hash lookup and an insert. slean's replacement takes a `keep` test, exactly the condition under which the callback returns its argument unchanged, and checks it first:

```rust
// slean (Rust): crates/slean-leanobj/src/replace.rs, ReplaceRec::apply, abridged
    pub fn apply(&mut self, e: &Expr, offset: u32) -> Expr {
        if (self.keep)(e, offset) {
            return e.clone();
        }
        let mut shared = false;
        if self.use_cache && !e.is_likely_unshared() {
            if let Some(r) = self.cache.get(&(e.obj().addr(), offset)) {
                return r.clone();
            }
            shared = true;
        }
        …
```

> **Core invariant:** a kept subterm is the same object the callback and the cache would have returned, so results, sharing and heartbeats are unchanged; only the cache holds fewer entries.

| Benchmark | Before | After |
|---|---|---|
| core/Simp | 77.619 G | 75.316 G (−2.97%) |
| core/Deriving | 83.369 G | 81.689 G (−2.02%) |
| big_omega | 18.879 G | 18.682 G (−1.04%) |
| core/Grind | 39.384 G | 39.016 G (−0.93%) |
| core/ParserMacro | 94.838 G | 94.773 G (−0.07%) |

*User-mode instructions, one run each on the same machine, without import images.*

## Fresh names during discrimination-tree lookup

The discrimination tree offers a cautionary case. Its lookup can skip computing the key of a term reached only through a wildcard edge, since a wildcard matches anything. Upstream Lean makes that change, and it looks like pure saving.

In Lean v4.36.0, computing a key can reduce the term, and reduction can unfold a `match`, which creates fresh names. The name generator's counter is part of the elaborator's state, and its value reaches the bytes of the `.olean.private` file. Skipping the key computation skipped those fresh names, and two Mathlib modules then produced different `.olean.private` files. slean keeps the half of that change that creates no names, and leaves out the other half.

## Rules for the hot paths

- **Borrow where compiled Lean borrows.** A read-only parameter taken owned costs two count updates per call, atomic on shared terms.
- **Keep Lean's allocations unless their absence is accounted for.** Each allocation is a heartbeat, and removing one changes the count.
- **Treat fresh names as output.** Any change that skips work which creates names can change the `.olean`, even when every returned value is the same.

## Sources

- Lean 4 v4.36.0: [src/Lean/Meta/ExprDefEq.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/ExprDefEq.lean), [src/Lean/Meta/WHNF.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/WHNF.lean), [src/Lean/Meta/DiscrTree.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/DiscrTree.lean), [src/Lean/LocalContext.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/LocalContext.lean) (`find?`) and [src/kernel/replace_fn.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/replace_fn.cpp) (`replace_rec_fn`).
- slean: [crates/slean-meta/src/expr_def_eq.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/expr_def_eq.rs), [crates/slean-meta/src/expr_match.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/expr_match.rs), [crates/slean-meta/src/meta_basic.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/meta_basic.rs) (`lctx_find`), [crates/slean-meta/src/discr_tree/main.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/discr_tree/main.rs) and [crates/slean-leanobj/src/replace.rs](https://github.com/vjeux/slean/blob/main/crates/slean-leanobj/src/replace.rs) (`ReplaceRec`).
- Measurements, as reported in commits [9f2c8a489](https://github.com/vjeux/slean/commit/9f2c8a489) (borrowed terms), [0ecab78a0](https://github.com/vjeux/slean/commit/0ecab78a0) (kept subterms) and [35c325ac0](https://github.com/vjeux/slean/commit/35c325ac0) (the discrimination-tree lookup).
