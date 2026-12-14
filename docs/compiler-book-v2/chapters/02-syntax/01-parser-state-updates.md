# In-place updates of the functional parser state

*Chapter 2, deep dive 1. Status: on.*

Lean's parser is written as pure functions. Every step takes a `ParserState` and returns a new one, and pushing a node onto the syntax stack is a functional update:

```lean
-- Lean 4 (stock): src/Lean/Parser/Types.lean, abridged
namespace SyntaxStack
…
def push (stack : SyntaxStack) (a : Syntax) : SyntaxStack :=
  { stack with raw := stack.raw.push a }
…
end SyntaxStack
…
def pushSyntax (s : ParserState) (n : Syntax) : ParserState :=
  { s with stxStack := s.stxStack.push n }
```

Read literally, each push builds a new state record, a new stack record and a new array. Compiled Lean does none of that. When the state has a single owner, reset and reuse write the new field into the old record, and `Array.push` appends to the old array in place ([Chapter 1](../01-objects/index.md#owned-and-borrowed-parameters-and-reset-and-reuse)).

So the cost of a functional parser depends on ownership: an update writes in place exactly when the state, the stack record and the array each have a single owner at that moment.

## Reset and reuse for a record update

Here is what Lean's compiler makes of a record update of the same shape, on a two-field structure:

```lean
-- Lean source
structure St where
  stack : Array Nat
  pos : Nat

def push (s : St) (n : Nat) : St := { s with stack := s.stack.push n }
```

```
-- Compiled IR (stock Lean v4.36.0, saveImpure), abridged
let stack := oproj[0] s;
let pos := oproj[1] s;
jp resetjp.1 _x.2 isShared.3 : obj :=
  let _x.4 := Array.push ◾ stack n;
  cases isShared.3 : obj
  | Bool.false =>
    oset _x.2 [0] := _x.4;  …                            -- reuse s's cell
  | Bool.true =>
    let reuseFailAlloc.7 := ctor_0[St.mk] _x.4 pos;  …   -- allocate a new cell
let isSharedCheck.8 := isShared s;
cases isSharedCheck.8 : obj
| Bool.false =>
  goto resetjp.1 s isSharedCheck.8
| Bool.true =>
  inc pos; inc stack; dec s;
  goto resetjp.1 ◾ isSharedCheck.8
```

When `s` is exclusive, the code reads the array out of the cell without a new reference, so the array keeps the owner it had, and `Array.push` appends in place if the array is exclusive and has room. The new array is written back into the same cell with `oset`. A full array still grows by reallocation, at an amortized constant cost per push.

When `s` is shared, the code retains both fields before letting go of `s`. The array now has two owners, `s`'s other holder and the new record, so the push copies it. The copy is what keeps the old version of `s` valid, and the new record and array it produces are exclusive, so the next push writes in place again.

Hand-written Rust must reproduce the first branch on purpose. Reading a field through a borrowed reference and cloning it is the natural Rust idiom, and it lands on the second branch every time.

## Three objects per push

A push touches three objects, each with its own count:

```
-- Illustrative: the three objects a push updates
ParserState ──stxStack──▶ SyntaxStack ──raw──▶ Array Syntax
 (record)                 (record)             (the elements)
```

If one of them is shared at the moment of the update, that one is copied, and the copy retains its fields, which makes the next level shared in turn. One extra owner of the state therefore costs three copies for that update, the last of them proportional to the number of elements on the stack. The copies are fresh. Even if several handles keep the old state, that snapshot forces this first copy, not one at every later push.

The parser performs a push or pop for every token and every node, so even a constant cost per step shows up on any large input. Copying a growing stack repeatedly can make parsing quadratic: it is enough to capture the *current* state once per element, or even once every few elements.

Take a stack that holds k nodes, with every record single-threaded and the array with spare room. With every level exclusive, a push writes one slot. If the state has a second owner at the push, the update allocates two records and an array and copies the k existing slots, retaining each of the k nodes. If a new second owner of the current state appears before each of n pushes, the pushes copy k + (k + 1) + … + (k + n − 1) slots, about n²/2 for a growing stack.

**Figure 2.5 — One push with an exclusive and with a shared state**

Flip the toggle and the three levels a push touches turn from updated in place to copied.

<!-- figure-spec
kind: interactive (control: one toggle "state shared: no / yes")
shows: the ParserState record and the SyntaxStack record, both single-threaded with count 1, and the raw array with k = 6 nodes and capacity 8; on "no", the new node is written into slot 6 of the same array; on "yes", the record, the stack record and the array are duplicated to the right (copies in rust), the six existing slots are copied, and the six old nodes each gain an incoming edge.
data: k = 6 nodes on the stack before the push, array capacity 8.
check: on "yes" the push allocates 2 records and 1 array and copies 6 existing slots; on "no" it allocates and copies nothing. The new syntax node itself is not counted.
-->

## Updating a field without a second owner

A Rust implementation of `{ s with stxStack := f s.stxStack }` has to read the old field, transform it, and store the result. The obvious code holds two owners of the field during the transform:

```rust
// Illustrative: the cloning form
let st = s.stx_stack().clone();          // second owner of the stack
let s = s.with_stx_stack(f(st));         // `f` sees a shared stack and copies it
```

`clone` takes a reference while the state still holds its own. `f` finds the stack shared and copies it, along with its array. The update is correct, but every step that is written this way pays for a full copy, because the clone creates a new second owner each time.

There are three ways to give `f` an exclusive field, and they differ in cost:

| Design | What each step costs | Measured |
|---|---|---|
| swap in a fresh empty value, then rebuild | one allocation for the placeholder, two record updates | `parsePrelude`: 2.499 G instructions |
| swap in a persistent empty placeholder | no allocation, two record updates | `parsePrelude`: 2.282 G |
| take the field out, leaving a boxed scalar | no allocation, one record update | `big_do`: 19.970 G against 20.100 G for the placeholder |

*`parsePrelude` is one of Lean's elaboration tests, measured as user-mode instructions with `perf stat` on a warm machine. The `big_do`, `big_struct` and `big_match` benchmarks were measured best of five after two warm-up runs, on one machine.*

The first design keeps the field exclusive, but each swap allocates a placeholder that dies at once. In a profile of `parsePrelude`, the object-freeing routine `lean_del_core_other` took 7.1% of samples with fresh placeholders and 5.4% with persistent ones.

The third design removes the remaining record update. It gains 0.65% on `big_do` and `big_struct` (2.652 G to 2.635 G) and 0.14% on `big_match` (9.996 G to 9.983 G). These gains are small because each design removes a constant cost per step, not an asymptotic one.

## Take-out updates

slean's state updates all go through one helper:

```rust
// slean (Rust): crates/slean-parser/src/safe/types.rs, abridged
fn update(s: ParserState, f: impl FnOnce(&mut lean_obj::CtorMut<'_>)) -> ParserState {
    let mut o = s.into_obj();
    f(&mut o.make_mut().expect("a ParserState"));
    ParserState::from_obj(o)
}
…
fn take_stack(m: &mut lean_obj::CtorMut<'_>) -> SyntaxStack {
    SyntaxStack::from_obj(m.take(STX_STACK_FIELD))
}
```

`make_mut` gives in-place access to the state's record, after copying it if it is shared. That is the `isShared` test of the compiled code: an exclusive record takes the first branch, and a shared one is copied, so an observer holding the old state never sees it change. `take` moves the stack out of the record and leaves the boxed scalar `box(0)` in its place, a word that owns nothing. The update then transforms the stack and writes it back with `set`.

Taking the stack out hands the transform exactly the reference the record held, without adding one. It does not make the stack exclusive if something else also references it: a stack with another owner is still shared, and the transform's own `make_mut` copies it.

The placeholder matters as much as the move. A field must hold some valid word while its value is out, and `box(0)` is an immediate, so it has no count to update and nothing to free. A persistent empty stack would also work, without allocation, but storing it and overwriting it costs a record update; the immediate costs a single store.

The same pattern covers every field that changes often:

- `modify_raw` updates the stack's array;
- `modify_cache` updates the parser cache, and a cache insert takes the hash map out and puts it back;
- `restore` sets three fields in one update;
- a memo hit in `with_cache_fn` sets the stack, `lhsPrec`, `pos` and `errorMsg` together;
- the token cache is refreshed the same way.

> **Core invariant:** a taken-out field is never observed. While it holds `box(0)`, the record is exclusive and owned by the update, and the field is always set back before the record is returned.

The record's field order is fixed by Lean's constructor (`STX_STACK_FIELD` is 0, `CACHE_FIELD` is 3), because compiled Lean code reads the same objects.

## Parser extension entries

The parser extension's state is a record of three tables: the token trie, the set of node kinds and the map of categories. Each `syntax` declaration and each imported module adds entries to them.

An insert into a table that has a second owner copies the path from the root to the changed entry, because every node on that path is shared; an exclusive table is updated in place. Cloning the table before the insert creates exactly that second owner. slean's `add_entry_impl` takes the table out of the extension state, inserts into it, and sets it back, with the same `take` and `set`.

On `import Lean` without precompiled images, which replays the parser entries of every imported module, the change that introduced these take-out inserts, together with making four frequently built parser-type names static, reduces start-up from 2.628 G to 2.598 G instructions (−1.2%), and from 804 ms to 796 ms of task clock, best of five on one machine.

## Borrowed walks over the token trie

Every token read walks the token trie. A trie node is a Lean object, and so is each child, so a walk that holds an owned reference to its current node pays an increment and a decrement per byte:

```rust
// Illustrative: an owning walk
let mut t: Obj = root.clone();
loop { t = child_of(&t, byte).clone(); … }      // one retain and one release per step
```

The token table is often shared between threads, and a shared object's count is multi-threaded, so each of those updates is then an atomic instruction on a shared cache line. A profile of start-up attributed 3.4% of instructions to the trie lookup and 1.0% to taking its children.

slean walks the trie by reference, because the trie stays alive for the whole call:

```rust
// slean (Rust): crates/slean-data/src/data/trie.rs, match_prefix, abridged
    let mut t: &Obj = t.as_obj();
    let mut res: Option<&Obj> = None;
    …
    loop {
        match view(t) {
            View::Leaf(v) => return done(if is_some(v) { Some(v) } else { res }),
            View::Node1(v, c2, t2) => {
                if is_some(v) {
                    res = Some(v);
                }
                if i < end && bytes[i] == c2 {
                    t = t2;
                } else {
                    return done(res);
                }
            }
            …
```

Only the value returned at the end is cloned. The change that introduced borrowed walks, measured together with the start-up changes stacked under it, took start-up from 0.348 G to 0.338 G instructions (−2.9%) on the same machine.

## Captures of the current state

All of these designs assume the state is exclusive when it is updated. Two kinds of second owner break that assumption, and they cost very different amounts.

A **saved state** is a deliberate second owner. A combinator that must be able to return to an earlier state keeps it, and the first update after the save copies what it touches, once. Lean's own backtracking avoids even that where it can: `orelseFn` saves only the stack size and the position, and restores them with `s.restore iniSz iniPos`, so the state itself keeps one owner.

A **capture of the current state that outlives its use** is the costly case. `withPosition` builds a closure that reads the state's position, and if the closure is still alive when the inner parser runs, the inner parser's first push copies all three levels. That is one copy per `withPosition` call. In a long list of structure instances, the call happens once per element while the stack keeps growing, so the copies add up to a quadratic cost.

[Chapter 1](../01-objects/03-rc-exclusivity-bugs.md#pattern-two-a-closure-that-outlives-its-application-withposition) works through that case. slean applies the closure, drops it, and only then runs the inner parser:

```rust
// slean (Rust): crates/slean-parser/src/safe/types.rs, adapt_cacheable_context_fn
    let cc = CacheableParserContext::from_obj(f.apply1(cacheable_of(c).clone().into_obj()));
    drop(f);
    run(p, &with_cacheable(c, cc), s)
```

> **Trade-off:** each change in this article removes a constant cost per step and keeps the code a close reading of Lean's functions. Avoiding repeated copies of a growing stack matters more than saving a constant cost on each push.

## Rules for code that updates parser state

- **Take the field out, update it, set it back.** Never clone a field of an exclusive record in order to rebuild the record.
- **Drop captures of the current state before running a parser.** A closure that holds the state while an inner parser runs costs a copy each time it is created; save positions and stack sizes instead of states where backtracking allows it, and keep a state only where it must be restored.
- **Walk shared structures by reference** when the structure outlives the walk, and clone only what you return.

## Sources

- Lean 4 v4.36.0: [src/Lean/Parser/Types.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Types.lean) (`ParserState`, `SyntaxStack`, `pushSyntax`), [src/Lean/Parser/Extension.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Extension.lean) (`addEntryImpl`), [src/Lean/Data/Trie.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Trie.lean) (`matchPrefix`) and [tests/elab/parsePrelude.lean](https://github.com/leanprover/lean4/blob/v4.36.0/tests/elab/parsePrelude.lean).
- slean:
  - [crates/slean-parser/src/safe/types.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/types.rs): `update`, `take_stack`, `modify_stack`, `modify_raw`, `modify_cache`, `restore`, `with_cache_fn`.
  - [crates/slean-parser/src/safe/basic.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/basic.rs): the token cache.
  - [crates/slean-parser/src/safe/extension.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/extension.rs): `modify_field`, `add_entry_impl`.
  - [crates/slean-data/src/data/trie.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/trie.rs): `find_q`, `match_prefix`.
  - [crates/lean-obj/src/obj.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/obj.rs): `make_mut`, `CtorMut::take`.
- Measurements, as reported in the commits that introduced each mechanism: [173ee7d3b](https://github.com/vjeux/slean/commit/173ee7d3b) (persistent placeholders), [b2225dd38](https://github.com/vjeux/slean/commit/b2225dd38) (one record update per step), [7e2f68233](https://github.com/vjeux/slean/commit/7e2f68233) (parser extension entries), [2e5a27315](https://github.com/vjeux/slean/commit/2e5a27315) (borrowed trie walks) and [288086b71](https://github.com/vjeux/slean/commit/288086b71) (the `withPosition` closure).
