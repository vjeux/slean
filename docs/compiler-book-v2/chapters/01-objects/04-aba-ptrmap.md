# Address-keyed caches and ABA reuse

*Chapter 1, deep dive 4. Status: on; tables keyed by object addresses own their keys, or rely on a stated owner that outlives them.*

## Address reuse in a visited table

Here is the whole problem, before any proof is involved:

```
// Illustrative
step 1   object X (the term g x) lives in the block at address A        table: { }
step 2   a walk visits X and records its address                        table: { A }
step 3   X's last owner lets go; the block at A is free again           table: { A }   ← no object lives at A
step 4   a new object Y (the term f x) is allocated in the block at A   table: { A }
step 5   the walk reaches Y, finds A in the table, and skips Y as visited
```

While an object is alive, no other object can occupy its block, so its address identifies it. Once it is freed, the same number can name a different object.

> **Core invariant:** an address identifies an object only while something keeps the object alive.

A table may therefore use an integer address as an identity key only if something keeps the object alive for as long as the table compares against it. In the two cases below, nothing dereferences a dangling pointer. The table compares one integer with another, finds them equal, and skips a term it has never seen.

## Visited sets for DAG traversal

Lean's terms share subterms. Take `t₀ = a` and `tₖ₊₁ = h tₖ tₖ`, which is `app (app h tₖ) tₖ`: two paths from each `tₖ₊₁` reach the same child object. Such a structure is a *directed acyclic graph* (DAG) rather than a tree.

A walk that treats `t₃₀` as a tree makes more than 2³⁰ visits, while the term has only 62 distinct objects: two application nodes per level, plus `h` and `a`. A *visited set*, keyed by each object's identity, lets the walk visit every object once. The cheapest identity is the object's address.

Lean has a type for exactly this purpose:

```lean
-- Lean 4 (stock): src/Lean/Util/PtrSet.lean, abridged
structure Ptr (α : Type u) where
  value : α
…
unsafe instance : BEq (Ptr α) where
  beq a b := ptrAddrUnsafe a == ptrAddrUnsafe b

/--
Set of pointers. It is a low-level auxiliary datastructure used for traversing DAGs.
-/
@[expose] unsafe def PtrSet (α : Type) :=
  Std.HashSet (Ptr α)
```

Two elements of a `PtrSet` are equal when they have the same address (`ptrAddrUnsafe`), whatever their contents, and the omitted `Hashable` instance hashes that address. The definitions are `unsafe` because an address is not a function of a value: two equal terms can live at different addresses, and one address can hold different terms at different times.

A second detail is easy to read past. `Ptr α` is a one-field structure whose field holds the value itself, so a `PtrSet` keeps a reference to every element. An element cannot be freed while it is in the set, and its address cannot be reused.

## Block reuse from per-page free lists

Within one allocator page, freed blocks form a last-in, first-out list. The owner thread pushes a freed block onto the front, and the next allocation from that page pops the front:

```rust
// Illustrative: the free and allocation steps of crates/slean-rt-core/src/alloc.rs, side by side
(*b).next = (*pg).free;    (*pg).free = b;          // free: push
let b = (*pg).free;        (*pg).free = (*b).next;  // allocate: pop
```

A size class is not one list, though. Each thread's heap keeps a queue of pages for each class, and each page has its own lists. Which block the next allocation gets depends on the thread, on the page at the head of that class's queue, on pages that became full or empty, and on every allocation in between.

In the simplest case, one thread, one page and nothing allocated in between, the next 32-byte allocation gets the block of the 32-byte object freed last. Every application node `f a` is 32 bytes, so a walk that frees one application node and builds another may well reuse its address.

Which block comes back varies from run to run, and between machines and allocators. mimalloc also serves allocations from per-page free lists of freed blocks, so the hazard does not depend on slean's allocator.

Lock-free programming calls a related failure the *ABA problem*: a thread reads value A, other threads change it to B and back to A, and a compare-and-swap that only checks for A concludes that nothing happened. Here no other thread is involved. The table recorded address A for object X, X died, Y appeared at A, and a membership test that compares only addresses concludes that Y was visited.

## Missed terms in `fun_cases` collection

A few terms first. A *goal* is a metavariable that is not yet filled in, together with its target type and the *hypotheses*, named facts and variables, available for filling it. When the target type is a proposition, filling the goal means proving it. A *metavariable*, written `?n`, is a placeholder for a term that is not known yet, and its *assignment* records the term it stands for once it is known.

`instantiateMVars e` replaces the assigned metavariables in `e` with their assignments. It returns `e` itself when there is nothing to replace. Otherwise it may return an existing term as it is, such as the assignment of a bare metavariable `?m` that needs no further work, or build new parent nodes around the replaced parts while reusing every unchanged subterm.

The tactic `fun_cases f` splits a goal into the cases of `f`'s definition. Used without arguments, it chooses the call of `f` to split on by searching the hypotheses and the goal for calls of `f`. Here is a small example, from slean's regression test:

```lean
-- Lean source: tests/lean/tactic/fun_cases_collect.lean (slean), abridged
def f : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def g (n : Nat) : Nat := n

theorem t1 (x : Nat) (key : ∀ m, (g m = g m → f m ≤ f m + 1) → True) : True := by
  refine key ?n (fun (h : g ?n = g ?n) => ?b)
  case n => exact x
  case b => fun_cases f <;> omega
```

`refine` leaves two goals: `?n`, a natural number, and `?b`, a proof of `f ?n ≤ f ?n + 1` under the hypothesis `h : g ?n = g ?n`. `case n => exact x` assigns `x` to `?n`.

In `case b`, the goal is therefore `f x ≤ f x + 1` once instantiated, and the hypothesis is `g x = g x`. `fun_cases f` should find the call `f x`, and `<;> omega` then proves each case with `omega`, Lean's decision procedure for linear arithmetic.

Stock Lean's collector, which `fun_cases` uses to search, keeps a `PtrSet` as its cache and records each term before it descends into it:

```lean
-- Lean 4 (stock): src/Lean/Meta/Tactic/FunIndCollect.lean, abridged
unsafe abbrev Cache := PtrSet Expr
unsafe def visit (e : Expr) : StateRefT Cache M Unit := do
  unless (← get).contains e do
    modify fun s => s.insert e
    match e with
      …
      | .app ..           => e.withApp fun f args => do
        if let .const declName _ := f then
          if declName = (← read).funName then
            …
              visitApp e (← read) args
```

The search itself visits each hypothesis and then the goal, all with one cache:

```lean
-- Lean 4 (stock): src/Lean/Meta/Tactic/FunIndCollect.lean, Collector.main, abridged
  go : StateRefT Cache M Unit := do
    for localDecl in (← getLCtx) do
      unless localDecl.isAuxDecl do
        if let some val := localDecl.value? then
          visit (← instantiateMVars val)
        else
          visit (← instantiateMVars localDecl.type)
    visit (← instantiateMVars (← mvarId.getType))
```

For each hypothesis that is not an auxiliary declaration, the collector instantiates its value if it has one, otherwise its type, and visits the result. Then it does the same with the goal's type. Before reading on, predict whether the search finds `f x`.

In stock Lean it does. Because `?n` is assigned, instantiating `h`'s type builds a new term, `g x = g x`, and the cache's `Ptr` entries keep its nodes alive until the search ends. The goal's new term, `f x ≤ f x + 1`, is built in other blocks, and the search records `f x`.

A collector that caches bare addresses can miss it. The instantiated hypothesis is visited, its addresses recorded, and then released: it has no other owner, so its blocks go back to their page's free list. Building the goal's term can pop those blocks again.

When the goal's nodes land at addresses the cache already holds, the collector skips them as visited, the call `f x` among them, and `fun_cases` fails with "Could not find suitable call of `f` in the goal". The same failure appears in a public project, `verse-lab/veil`: with a bare-address cache, `fun_cases tryExploreNeighbor` fails in two of its model checker's files, which stock Lean compiles.

slean's collector uses a map from each visited address to the expression itself, a `HashMap<usize, Expr>` whose values keep the expressions alive until the walk ends, as Lean's `Ptr` entries do.

> **Figure 1.11 — Address reuse with bare and owning caches** *(interactive)*
>
> - **Concept:** a table of bare addresses can mistake a new object for a visited one after the allocator reuses a freed block; a table that owns its keys cannot.
> - **Initial state:** a simplified model in which each instantiated type is two new 32-byte nodes, its top node and the call inside it. One thread and one allocator page with free blocks A1 to A6, the free list in that order, and no other allocations; the shared nodes `f`, `g` and `x` are allocated elsewhere and stay allocated. The cache is empty. A toggle chooses the cache: *bare addresses* or *addresses that own their keys*; the two modes differ in nothing else.
> - **Reader controls:** `Step` performs the collector's next action: build the hypothesis's term (its call `g x` takes A1, its top node takes A2), visit it, release it, build the goal's term, visit it. `Reset`.
> - **Readouts:** each distinct object (`g x`, the hypothesis's top node, `f x`, the goal's top node), its block and its remaining owners; the free list from top to bottom; the cache's entries, with the object each one keeps alive, if any; the calls of `f` found.
> - **Caption:** With bare addresses, releasing the hypothesis leaves the cache holding A1 and A2 with no object behind them, a state the reader can stop at. The release frees the top node, then `g x`, so the free list starts A1, A2. The goal's `f x` takes A1 and its top node A2; the visit finds A2 in the cache and skips the whole goal. With owned keys, the hypothesis's nodes stay allocated, the goal takes A3 and A4, and the call is found. This is one possible allocation order, not the one the test is guaranteed to produce.
> - **By hand:** bare addresses find 0 calls; owned keys find 1.

## Case study: a missed dependency in `subst`

The same pattern produces a harder failure in a larger setting. slean's corpus runs elaborate public Lean projects and compare the outcome with stock Lean's. With a bare-address visited set in `DependsOn`, the file `Graphplay/Algorithm/ParityWL.lean` of the project `emberian/graphplay` fails with the kernel error `(kernel) application type mismatch: Eq.symm hu✝ argument has type (ψ x).fst = u✝¹`.

The error comes from `subst`, a tactic that eliminates a local variable using an equation that mentions it, such as `hu : (ψ x).fst = u`, by replacing the variable everywhere; the tactic chooses which side to eliminate.

To build the replacement correctly, `subst` needs a *motive*, the function that describes how the goal depends on what is being eliminated. If the goal mentions the proof `hu` itself, the motive must abstract over that proof too, because changing `u` also changes the type of any proof that mentions `u`. So `subst` asks `exprDependsOn` whether the goal depends on `hu`.

> **The shape, from slean's regression test** (`tests/lean/tactic/subst_dep_elim.lean`, abridged; `V`, `adj`, `N`, `nmap`, `symm`, `Tag`, `val`, `ψ`, `x` and `y` are parameters of the example)
>
> ```lean
> -- Lean source: tests/lean/tactic/subst_dep_elim.lean (slean), abridged
> have h1 : ∀ (u : V) (hu : (ψ x).fst = u) (v : V) (hv : (ψ y).fst = v)
>     (huv : adj (ψ x).fst (ψ y).fst)
>     (heq' : val (ψ x).snd ⟨(ψ y).fst, nmap huv⟩ = val (ψ y).snd ⟨(ψ x).fst, nmap (symm huv)⟩),
>     val (ψ x).snd ⟨v, by rw [← hv]; exact nmap huv⟩
>       = val (ψ y).snd ⟨u, by rw [← hu]; exact nmap (symm huv)⟩ := by
>   rintro _ rfl _ rfl _ heq'
>   exact heq'
> ```
>
> `rintro` introduces the binders one by one, and each `rfl` pattern eliminates the equation it names with `subst`. The proofs written `by rw [← hu]; …` inside the statement are elaborated as metavariables whose delayed assignments mention `hu`, so the goal does depend on `hu`, but only through those assignments.

Stock Lean's `DependsOn` walk looks through assignments as it goes:

```lean
-- Lean 4 (stock): src/Lean/MetavarContext.lean, namespace DependsOn, abridged
      | e@(.app ..)      => do
        let f := e.getAppFn
        if f.isMVar then
          let e' ← instantiateMVars e
          if e'.getAppFn != f then
            visitMain e'
          else if pm f.mvarId! then
            return true
          …
```

At an application whose head is a metavariable, the walk instantiates the application. If the head changed, the metavariable was assigned, and the walk visits the instantiated term; otherwise it treats the head as unassigned.

The visited set, a field of the walk's state, is an `ExprSet`: a `Std.HashSet Expr` whose equality is `Expr.eqv`, alpha-equivalence that ignores binder annotations. Like a `PtrSet`, it holds a reference to every term it contains.

A version of the walk that keeps its visited set as bare addresses frees the new terms that `instantiateMVars` builds as soon as their visit returns. Instantiation can also replace stored assignments with normalized ones, freeing the old objects, while their addresses stay in the set. The failure then unfolds in order:

1. Later instantiations allocate new nodes at some of those addresses.
2. The walk skips those nodes as visited, with every free variable inside them.
3. `exprDependsOn` answers false for `hu`.
4. `subst` builds a motive that does not abstract over the proof, and the resulting proof term is ill-typed.
5. The kernel rejects it.

The kernel checks every proof independently of the elaborator (Chapter 6), so this failure makes slean reject a valid file; it cannot make slean accept an invalid proof.

slean's walk keeps the address set and holds each visited term alive until the walk ends:

```rust
// slean (Rust): crates/slean-meta/src/expr_def_eq.rs, abridged
struct Visited {
    addrs: FxHashSet<usize>,
    keep: Vec<Expr>,
}
…
    /// Whether `e` is new (and, if so, records it).
    fn insert(&mut self, e: &Expr) -> bool {
        if self.addrs.insert(e.as_obj().addr()) {
            self.keep.push(e.clone());
            true
        …
```

Lean's set compares by alpha-equivalence and slean's by address, so the two walks can differ in one direction: slean's may visit a separately allocated term that is equivalent to one it has seen, which Lean's would skip.

While the walk runs, the dependency question and the local context do not change, and neither does what each assignment denotes. Instantiation can replace a stored assignment with a normalized one, a new object, but one that means the same thing for this question. Visiting an equivalent term again therefore gives the same answer and costs only work.

Normalization does not keep the old assignment object alive; only the visited table can do that. What slean's walk must never do is skip a term it has not seen, and holding every key rules that out.

## Identity keys and their lifetimes

| Approach | Identity | What keeps keys valid | Lookup | Extra lifetime |
|---|---|---|---|---|
| structural set (`ExprSet`) | alpha-equivalence | the set holds its values | a cached hash, then a comparison on collisions | until the set is dropped |
| bare addresses plus kept references (`Visited`) | address | the `keep` vector | one hash of a word | until the walk ends |
| entries that hold their keys (`PtrSet`, `PtrMap`) | address | each entry's reference | one hash of a word | until the entry goes |
| bare addresses over objects kept alive otherwise | address | an owner the walk already holds, such as its root | one hash of a word | none beyond that owner |
| stable identifiers (Chapter 6's term store) | identifier | the store | an index | as long as the store |

A structural comparison alone would not have prevented either failure: what matters in both is that the cache owns what it compares against, and stock `ExprSet` does.

Concurrent code delays the reuse of freed memory with hazard pointers or epoch-based reclamation, in which every thread announces the references it may still compare against. Those schemes protect memory that is being reclaimed, not every logical change of a key, and they need every walk's participation. Here, each walk can keep its own temporaries alive more simply.

## `PtrMap` and `PtrSet`

slean's rule is that a table keyed by object addresses must hold a reference to each key, or keep every key alive by some other means for the table's whole life. The types in `crates/lean-obj/src/ptrmap.rs` make the first option the default. A `PtrMap` stores each key next to its value:

```rust
// slean (Rust): crates/lean-obj/src/ptrmap.rs, abridged
pub struct PtrMap<K: Value, V> {
    map: HashMap<usize, (K, V), BuildHasherDefault<AddrHasher>>,
}
…
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.map.insert(k.as_obj().addr(), (k, v)).map(|(_, v)| v)
    }
```

`PtrMap::insert` takes its key by value, so the caller's reference moves into the entry without a clone. A `PtrSet` stores the key object as the entry's value:

```rust
// slean (Rust): crates/lean-obj/src/ptrmap.rs, abridged
pub struct PtrSet<K: Value> {
    map: HashMap<usize, K, BuildHasherDefault<AddrHasher>>,
}
…
    /// Adds `k` (taking a new reference to it); whether it was absent.
    pub fn insert(&mut self, k: &K) -> bool {
        match self.map.entry(k.as_obj().addr()) {
            std::collections::hash_map::Entry::Occupied(_) => false,
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(k.clone());
                …
```

Both tables are keyed by the address, and both store the key object with it. `PtrSet::insert` borrows its key and clones it only when the entry is new. Removing an entry, clearing a table or dropping it releases the references it held.

The hasher, `AddrHasher`, mixes each word it is given (an address, or the word of an immediate) with a rotation, an exclusive-or and one multiplication by a large odd constant. Its final step rotates the result so that the well-mixed high bits reach the bucket index.

## Reference-count effects of owning keys

Holding a reference has side effects in Lean's object model, and `PtrSet`'s documentation says so. While the set and another owner both hold a counted single-threaded object, the object is not exclusive, and an update through the other owner copies it. Once the other owner lets go, the set may be the object's only owner. Immediates and persistent objects have no count to change.

Some of Lean's algorithms read counts on purpose. Lean's kernel term walks call `is_likely_unshared`, which is true when a node's count is exactly 1 or −1: its only reference, single- or multi-threaded. They skip caching such a node, because a node with one reference has one parent in the term at hand.

Lean's header calls this a conservative heuristic for deciding when to cache: it does not establish unique access, because the term is borrowed and another thread could add a reference meanwhile. A node with one reference can still be reached along two paths through a shared ancestor, and the ancestor's own cache entry covers that case.

A walk whose cache held references would make every node it had seen look shared, and so it would cache differently from Lean. The consequences chain:

1. the walk caches nodes that Lean's walk skips;
2. its results can share memory differently;
3. later updates then copy and allocate differently;
4. allocations that are counted change heartbeats.

Where slean must reproduce Lean's behavior exactly, it keeps bare addresses and relies on another owner that outlives the table. slean's `instantiateMVars`, for example, keys its caches by objects that its input, the metavariable assignments and saved vectors keep alive.

An audit of slean's address-keyed tables applies the rule. The `instantiateMVars` caches are safe for that reason. The linters `check_univs` and `unused_variables` walk borrowed graphs that stay alive for the whole run and visit no temporaries, and `missing_docs` and `constructor_as_variable` key their tables by source positions, not addresses.

The linter's range memos key syntax and info nodes by address. Every node they see stays alive for the run, so bare addresses would be safe, but they use `PtrMap` anyway, so that their safety does not rest on that argument. The rule and the default types keep new tables from depending on such arguments at all.

## Choosing a key for a term cache

- **Use `PtrMap` or `PtrSet`** whenever the cache sees terms it did not receive from a long-lived owner: anything built during the walk, such as instantiated terms, normalized assignments or intermediate results.
- **Use bare addresses** only when a named owner outlives the table and holds every key, such as the walk's root, the metavariable assignments or a vector of inputs, and when the walk must leave counts untouched to match Lean's `is_likely_unshared` behavior.
- **Use structural equality (`ExprSet`, `Expr.eqv`)** when the question depends on what a term says rather than which object it is, and equivalent terms built separately must hit the same entry.

## Sources

- Lean 4 v4.36.0:
  - [src/Lean/Util/PtrSet.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/PtrSet.lean): `Ptr`, `PtrSet`, `PtrMap`.
  - [src/Lean/MetavarContext.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/MetavarContext.lean): `DependsOn`.
  - [src/Lean/Meta/Tactic/FunIndCollect.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/FunIndCollect.lean): the `fun_cases` collector.
  - [src/Lean/Expr.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean): `ExprSet`, `Expr.eqv`, `Expr.equal`.
  - [src/kernel/expr.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr.h): `is_likely_unshared`.
- slean:
  - [crates/lean-obj/src/ptrmap.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/ptrmap.rs): `PtrMap`, `PtrSet`, `AddrHasher` and the test `ptr_set_keeps_its_elements_alive`.
  - [crates/lean-obj/src/obj.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/obj.rs): `addr`, `is_exclusive`, `is_likely_unshared`.
  - [crates/slean-meta/src/expr_def_eq.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/expr_def_eq.rs): `Visited`.
  - [crates/slean-leanobj/src/instantiate_mvars.rs](https://github.com/vjeux/slean/blob/main/crates/slean-leanobj/src/instantiate_mvars.rs): assignment normalization and its saved vectors.
  - [crates/slean-tactic/src/meta/tactic/fun_ind_collect.rs](https://github.com/vjeux/slean/blob/main/crates/slean-tactic/src/meta/tactic/fun_ind_collect.rs): the collector and its cache.
  - [crates/slean-rt-core/src/alloc.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/alloc.rs): the free lists.
  - Regression tests: [tests/lean/tactic/subst_dep_elim.lean](https://github.com/vjeux/slean/blob/main/tests/lean/tactic/subst_dep_elim.lean) and [tests/lean/tactic/fun_cases_collect.lean](https://github.com/vjeux/slean/blob/main/tests/lean/tactic/fun_cases_collect.lean).
  - Specification: [specs/003-memory-safety/spec.md](https://github.com/vjeux/slean/blob/main/specs/003-memory-safety/spec.md) (identity-keyed tables).
- Commits: [345c66db5](https://github.com/vjeux/slean/commit/345c66db5) (`DependsOn`), [d508739b6](https://github.com/vjeux/slean/commit/d508739b6) (the collector), [e96b8ca2f](https://github.com/vjeux/slean/commit/e96b8ca2f) (`PtrSet` beside `PtrMap`, and the audit) and [3f42d50ae](https://github.com/vjeux/slean/commit/3f42d50ae) (the linter memos).
- Corpus projects: [emberian/graphplay](https://github.com/emberian/graphplay) and [verse-lab/veil](https://github.com/verse-lab/veil).
