# Reference-count bugs: quadratic copying and leaked references

*Chapter 1, deep dive 3. Three failure patterns in hand-written ownership code.*

In a no-op build of Mathlib, in which every target is already up to date, a Rust version of Lake's build functions that clones where it should move makes 40,276 copies of arrays longer than 3,000 elements; stock Lean makes 5,729. Most of the difference comes from one line:

```rust
// Illustrative: the cloning form
let inputs = LArray::<Obj>::cast_ref(inputs).clone().push(t2.clone());
```

The correct form is two lines:

```rust
// slean (Rust): crates/slean-lake/src/build/trace.rs, abridged
let inputs = LArray::<Obj>::from_obj(m.take(1));
m.set(1, inputs.push(t2).into_obj());
```

The difference is one owner. The first form clones, so a second owner of the array is alive while it pushes, and the push cannot write in place; the second moves the array out of its only owner first.

This article works through three failure patterns of this kind, each illustrated by a real case in slean's Rust code. In none of them is a count wrong. Each count describes the owners exactly; the code keeps an owner it does not mean to keep, or fails to release one. Two of the patterns turn linear work quadratic, and the third keeps memory alive.

## The cost of a second owner in `Array.push`

The cost of a push follows the three cases of `lean_array_push` from [the backbone](index.md#owned-and-borrowed-parameters-and-reset-and-reuse): an exclusive array takes the element in place when it has room and moves its words when it is full, and a shared array is copied element by element.

Take an array that starts empty with capacity 4 and push 10,000 numbers into it. If the array stays exclusive, it grows when its size reaches 4, 10, 22, 46, 94 and so on, and the eleven moves before it passes 10,000 elements shift 12,260 slots in total.

Now suppose something keeps a second owner of the *current* array at every push. Push number k then copies the k − 1 elements already there, and the 10,000 pushes copy 0 + 1 + … + 9,999 = 49,995,000 slots, making 10,000 arrays besides the first.

Those are copies of element words. Small numbers are immediates, so they have no count to update, and arrays are allocated without heartbeats, so none of this shows in the heartbeat count.

The condition matters. One extra owner of an *old* version forces only one copy: the next push copies that version into a new array, which is exclusive, and the pushes after it are in place again.

> **Quadratic condition:** a second owner of the *current* array at every update is enough to make copying quadratic, and so is one at every second or every tenth update; an extra owner of an old version costs a single copy.

Compiled Lean keeps such an accumulator exclusive without any help:

```lean
-- Lean source
def collect (n : Nat) : Array Nat := Id.run do
  let mut acc := #[]
  for i in List.range n do
    acc := acc.push i
  return acc
```

In the code stock Lean v4.36.0 generates, the loop passes `acc` to `Array.push` as an owned argument, so each push consumes the only reference. The initial `#[]` is a closed constant with the persistent count 0, so the first push copies it into an array of capacity 2, with no elements to copy, and every later push finds an exclusive array.

> **Figure 1.9 — `Array.push` on an exclusive and a shared array** *(interactive)*
>
> - **Concept:** the same `push` writes one slot or copies the whole array, depending on whether the array is exclusive.
> - **Initial state:** a fresh empty array with capacity 4 and `m_rc = 1`, drawn as its header and slots, and a plot of slots moved or copied against pushes performed.
> - **Reader controls:** `Push` appends the next number; `Push 100` performs a hundred pushes. `Keep this version` gives the current array a second owner once, which forces the next push to copy it. A mode switch, `Keep every version`, gives the current array a second owner before every push. `Reset` restores the fresh array.
> - **Readouts:** size, capacity and count of the current array, the capacity following the runtime's rule (an exclusive full array grows to 2·(capacity + 1); a shared copy grows to that whenever capacity < 2·size + 1); existing slots moved or copied by the last push, not counting the new element; the running total; arrays allocated, including the first.
> - **Caption:** Exclusive pushes move slots only when the array is full, a staircase on the plot. `Keep this version` adds one step. `Keep every version` turns the staircase into a parabola.
> - **By hand:** 100 exclusive pushes move 4 + 10 + 22 + 46 + 94 = 176 slots and end with capacity 190, in 6 arrays. With every version kept, they copy 0 + 1 + … + 99 = 4,950 slots, in 101 arrays.

## Pattern one: cloning a field before updating it (`BuildTrace.mix`)

Lake, Lean's build system (Chapter 9), decides what to rebuild by comparing *traces*. A *build target* is something Lake can produce, such as a module's compiled files, and its trace summarizes everything the target was built from: a hash, a modification time and, for diagnostics, an array of the traces of its inputs. A *no-op build* is one in which every trace matches and nothing is rebuilt; it still computes every trace.

```lean
-- Lean 4 (stock): src/lake/Lake/Build/Trace.lean, abridged
public structure BuildTrace where
  caption : String := ""
  inputs : Array BuildTrace := #[]
  hash : Hash
  mtime : MTime
…
public def mix (t1 t2 : BuildTrace) : BuildTrace where
  caption := t1.caption
  inputs := t1.inputs.push t2
  hash := Hash.mix t1.hash t2.hash
  mtime := max t1.mtime t2.mtime
```

A module's trace is built by mixing in input traces one at a time, often one per import. The trace being built is an *accumulator*: each `mix` takes it and returns the next version. Compiled by Lean, `mix` takes `t1` owned. When `t1` is exclusive, reset and reuse write the result into `t1`'s own cell, and if `t1.inputs` is exclusive too and has room, the push happens in place.

slean has a Rust version of Lake's build functions. Written with a clone, its `mix` reads:

```rust
// Illustrative: the cloning form of build_trace_mix (after crates/slean-lake/src/build/trace.rs)
pub fn build_trace_mix(t1: Obj, t2: Obj) -> Obj {
    let (caption, inputs, m1, h1) = fields(&t1);
    …
    let caption = LString::cast_ref(caption).clone();
    let inputs = LArray::<Obj>::cast_ref(inputs).clone().push(t2.clone());
    trace(caption, inputs.into_obj(), hash, mtime)
}
```

The function owns `t1`, and through it the `inputs` array. `inputs.clone()` takes a second reference while `t1` still holds the first, so the array has two owners at the moment of the push, which copies it. Only at the end of the function does `t1` go away and release the original. Every mix therefore copies the current inputs array, which is exactly the quadratic condition: a fold of n mixes copies 0 + 1 + … + (n − 1) trace references.

The correct form does what the compiled code does. After computing the new hash and modification time, it updates `t1`'s own cell:

```rust
// slean (Rust): crates/slean-lake/src/build/trace.rs, build_trace_mix, abridged
…
let mut t = t1;
let mut m = t.make_mut().expect("a BuildTrace is a structure");
let inputs = LArray::<Obj>::from_obj(m.take(1));
m.set(1, inputs.push(t2).into_obj());
m.set(2, mtime);
m.set_u64(0, hash);
drop(m);
t
```

Three steps combine here, and each can fail separately:

1. `make_mut` gives in-place access to `t1`'s cell if the trace is exclusive. If it is shared, it first makes a shallow copy, which retains the copy's fields, the inputs array among them.
2. `take(1)` moves the cell's reference to the array into a local variable instead of cloning it.
3. The push writes in place only if the array itself is exclusive at that point and has room; otherwise it grows or copies, as `lean_array_push` always does.

The same pattern appears in more than one place, and the measurements below change several of them together:

- `mix`;
- `JobState.merge`, which moves the first job state's log and trace instead of cloning them;
- the step that builds a module's import information, which moves its fields;
- the way a synchronous step over a finished task runs.

That last one needs a two-job example. Say job A has finished with value `a`, and job B has finished with `b`. `A.zipWith f B` with `sync := true` combines them. Stock Lean's `lean_task_map_core` sees that the task is finished and runs the function at once on the calling thread, so a value that never passed through a worker thread reaches `f` still single-threaded, and exclusive if this job was its only owner.

A version that always hands the value through a thread-shared handle marks it multi-threaded, and a multi-threaded value is never exclusive, so every later update of it copies. slean runs such a step at once, as the runtime does.

One structure still copies with those changes alone. `Mathlib.lean` imports about 7,000 modules, and Lake builds its import information with a chain of synchronous `zipWith` steps, one per import. As soon as one import's job is still running, its step runs as a task, every later step waits on that task, and each result arrives multi-threaded and is copied.

`zip_fold` replaces a run of such steps with one job that waits for each job in import order and then runs the whole fold in one closure, with the accumulator exclusive throughout. It keeps the chain's meaning: if any job fails, the result is an error at position 0, and every job's state, its log included, is still merged.

| No-op Mathlib build | Wall time | Copies of arrays > 3,000 elements |
|---|---|---|
| stock Lean | 3.93–4.69 s | 5,729 |
| slean, cloning at each update | 8.21–8.95 s | 40,276 |
| `mix`, merge, import information and finished tasks moved, together | 5.44–6.24 s | 25,850 |
| all of the above plus `zip_fold` | 3.90–4.93 s | 5,722 |
| stock Lean, alternating with the previous row | 3.92–6.52 s | 5,729 |

*All rows: the same shared 166-core machine, Mathlib v4.36.0 with a populated build cache, all 18,249 jobs up to date; ranges over runs; copies counted with a debugger breakpoint. With the cloning form, a profile puts 17% of samples in `lean_copy_expand_array` and 16% in `lean_del_core_other`, which frees objects. slean's separate build engine (Chapter 9) does the same build in 1.60–1.67 s by a different path.*

| Pattern one at a glance | |
|---|---|
| Input | a no-op build of Mathlib through slean's Rust version of Lake's functions |
| Symptom | 8.21–8.95 s against 3.93–4.69 s; 40,276 large array copies against 5,729 |
| Explanations to tell apart | more work than Lake does, or the same work done by copying |
| Distinguishing observation | the copies, caught at a breakpoint, are pushes onto shared trace inputs |
| Design | move fields out of exclusive cells; run synchronous steps over finished tasks inline; `zip_fold` |
| Residual cost | a trace with another owner still copies its inputs once, as in stock Lean |

## Pattern two: a closure that outlives its application (`withPosition`)

Lean's parser is built from *parser combinators*, functions that take parsers and return new ones; `p >> q`, for example, runs `p` and then `q`. Every parser function takes a context `c`, which describes the input and does not change while it runs, and a state `s`, which it updates and returns:

```lean
-- Lean 4 (stock): src/Lean/Parser/Types.lean, abridged
structure SyntaxStack where
  private raw  : Array Syntax
  private drop : Nat
…
structure ParserState where
  stxStack : SyntaxStack := .empty
  …
  lhsPrec  : Nat := 0
  pos      : String.Pos.Raw := 0
  cache    : ParserCache
  errorMsg : Option Error := none
  recoveredErrors : Array (String.Pos.Raw × SyntaxStack × Error) := #[]
```

`pos` is the current position in the input, in bytes. Each piece of syntax a parser recognizes is pushed onto the *syntax stack*, and parser results are memoized in `cache`. The stack is three objects deep: the state record points to a `SyntaxStack` record, which points to the array `raw`. As long as all three are exclusive, a push writes in place.

The slow case is a long list of structure instances. A two-element example of its shape:

```lean
-- Illustrative
def refs : List Entry := [
  { id := 1, title := "A", year := 2001, kind := .book, pages := 10, note := "" },
  { id := 2, title := "B", year := 2002, kind := .paper, pages := 12, note := "" }]
```

While the parser works through such a list, the syntax of the entries already parsed waits on the stack, so the stack grows with the list. The fields of each structure instance are parsed by `sepByIndent`, which wraps its parser in `withPosition`:

```lean
-- Lean 4 (stock): src/Lean/Parser/Basic.lean
def withPosition : Parser → Parser := withFn fun f c s =>
    adaptCacheableContextFn ({ · with savedPos? := s.pos }) f c s

-- Lean 4 (stock): src/Lean/Parser/Types.lean
def adaptCacheableContextFn (f : CacheableParserContext → CacheableParserContext) (p : ParserFn) : ParserFn := fun c s =>
  p { c with toCacheableParserContext := f c.toCacheableParserContext } s
```

In `withPosition`, `f` is the inner parser's function, `c` the context and `s` the state. The expression `{ · with savedPos? := s.pos }` is a function: given a context, it returns the same context with `savedPos?` set to the current byte position. Indentation-sensitive parsers later compare a token's column with the column of that saved position.

The function mentions `s`, so Lean compiles it to a closure that *captures* the state: the state becomes one of the closure's fixed arguments, and the closure owns a reference to it. In compiled Lean the closure lives only briefly.

`adaptCacheableContextFn` applies it with `lean_apply_1`, which consumes it: an exclusive closure is freed during the call, its fixed argument moves into the function, and the function reads `s.pos` and releases the state. By the time `p` runs, the state has one owner again.

A Rust version can apply the closure through a method that borrows it:

```rust
// slean (Rust): crates/lean-obj/src/closure.rs, abridged
/// `f a`, allocating no argument vector (`lean_apply_1`).
pub fn apply1(&self, a: Obj) -> Obj {
    …
    unsafe { Obj::from_raw(lean_apply_1(self.0.clone().into_raw(), a.into_raw())) }
}
```

`apply1` hands `lean_apply_1` a clone of the closure. An adapter that takes `f` by reference therefore keeps the caller's closure alive:

```rust
// Illustrative: the borrowing form (after crates/slean-parser/src/safe/types.rs)
pub fn adapt_cacheable_context_fn(f: &Closure, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let cc = CacheableParserContext::from_obj(f.apply1(cacheable_of(c).clone().into_obj()));
    run(p, &with_cacheable(c, cc), s)
}
```

The closure, and the state it captured, stay alive through `run(p, …)`, so inside every `withPosition` the state record has two owners. Follow the first push inside `p`:

1. The state record is shared, so the update copies it shallowly, which retains its fields: the `SyntaxStack` record now has two owners, the old state and the new one.
2. Updating the stack record copies it in turn, which gives `raw` two owners.
3. The push onto `raw` then copies the whole array, every piece of syntax on the stack.

Later pushes inside the same `p` find the new copies exclusive and write in place. The first insert into the parser cache likewise copies the cache's table.

So each call of `withPosition` pays one copy of the stack and one of the cache. The next structure instance in the list makes a new call, capturing the new state, whose stack is longer by the entry just parsed, and pays again. A list of n entries therefore copies about n²/2 stack slots in all. A profile puts 29% of samples in array copies made on the way to cache inserts, and 34% in `lean_del_core_other`, which frees the copies.

slean's version takes `f` by value and drops it before `p` runs:

```rust
// slean (Rust): crates/slean-parser/src/safe/types.rs, abridged
pub fn adapt_cacheable_context_fn(
    f: lean_obj::closure::Closure,
    …
) -> ParserState {
    let cc = CacheableParserContext::from_obj(f.apply1(cacheable_of(c).clone().into_obj()));
    drop(f);
    run(p, &with_cacheable(c, cc), s)
}
```

`adaptUncacheableContextFn` does the same, and a documentation parser keeps only the syntax stack's size through `run(p, …)`, not a clone of the stack. Releasing the closure removes an unintended owner. A legitimate one, such as a parser that keeps the old state to backtrack to it, can still make an update copy.

| Entries | Stock Lean | slean, closure kept alive | slean, closure released |
|---|---|---|---|
| 500 | 69 ms | 412 ms | 107 ms |
| 1,000 | 122 ms | 1.49 s | 210 ms |
| 2,000 | 243 ms | 5.55 s | 468 ms |
| 4,000 | 609 ms | 22.7 s | 929 ms |
| 8,000 | 1.23 s | not measured | 1.92 s |

*Parsing time as reported by Lean's profiler, for a list of six-field structure instances; the two slean columns are two builds of the same tree that differ only in when the closure is released.*

With the closure kept alive, each doubling of the input roughly quadruples the time; with it released, the time roughly doubles, as for stock Lean. The whole 4,000-entry file, compilation included, takes 32.7 s against 11.0 s.

A file in the test corpus with 152,000 such entries would take about nine hours of parsing alone with the closure kept alive, extrapolated. Lists of subtypes `{ x // p }` show the same pattern, and lists of numerals, strings, tuples, anonymous constructors `⟨…⟩` and array literals do not.

> **Figure 1.10 — `ParserState` capture under `withPosition`** *(interactive)*
>
> - **Concept:** a closure that captures the state makes the first update under it copy three levels, the state record, the stack record and the raw array, and each new capture of a longer stack pays again.
> - **Initial state:** a list of 4 entries to parse; a parser state, its `SyntaxStack` record and its `raw` array, all with `m_rc = 1`, the array empty with spare capacity for every push of the model; the cache drawn but not modeled. In this model each entry leaves one node on the stack (the real stack also holds separators). Two columns: compiled Lean, and a version that keeps the closure alive.
> - **Reader controls:** `Step` advances both columns through the same events for the next entry: capture the current state in a new closure, apply the closure, push the entry's node inside `p`, and finish the entry, which releases whatever still holds the old state. `Reset`.
> - **Readouts:** the count of each of the three objects; whether the closure is alive; which levels the push copied; stack slots copied so far.
> - **Caption:** In compiled Lean the closure is gone before `p` runs, and every push writes in place. In the second column the closure is alive during `p`: the push copies the state record, then the stack record, then the array, and the next entry captures the new, longer state and pays again.
> - **By hand:** for 4 entries the closure-keeping version copies 0 + 1 + 2 + 3 = 6 stack slots; for n entries, n(n − 1)/2.
> - **Test annotation:** the regression test's probe records 2 references when the closure is released and 3 when it is not. Those are counts of a captured test array, not of a parser state.

| Pattern two at a glance | |
|---|---|
| Input | a list of structure instances; 4,000 entries take 22.7 s to parse with the closure kept alive |
| Symptom | parsing time growing about fourfold per doubling of the list |
| Explanations to tell apart | slow parsing of each entry, or copying that grows with the list |
| Distinguishing observation | the profile: array copies on the cache-insert path, and the freeing of those copies |
| Design | release the closure before running the inner parser |
| Residual cost | 929 ms against stock Lean's 609 ms at 4,000 entries |

## Pattern three: closures over borrowing entry points

The third pattern keeps memory alive. It concerns `hygieneInfoFn`, a parser function whose compiled code borrows its context argument: it reads the context, and its caller keeps the duty to release it.

A closure over such a function must point at its `_boxed` entry point, for the reason [the backbone](index.md#owned-and-borrowed-parameters-and-reset-and-reuse) gives. In the style of the C that Lean emits:

```c
// Illustrative: in the style of the C that Lean emits
lean_object* l_hygieneInfoFn(b_lean_obj_arg c, lean_obj_arg s);        // borrows c

lean_object* l_hygieneInfoFn___boxed(lean_obj_arg c, lean_obj_arg s) {  // owns c
    lean_object* r = l_hygieneInfoFn(c, s);
    lean_dec(c);
    return r;
}
```

A closure that points at the plain entry point instead receives an owned `c` at each application, passes it to a function that only borrows it, and never releases it. Each affected application leaks one reference per borrowed parameter.

In slean's Rust code, six closures are built over compiled Lean functions that borrow a parameter:

- in the parser, over `hygieneInfoFn` and `eoiFn`, which borrow the parser context;
- in the elaborator, over `withInfoHole`'s inner function and three notation helpers that borrow the macro context (`expandNotationItemIntoSyntaxItem`, `expandNotationItemIntoPattern` and `mkUnexpander`).

Each must name the `_boxed` entry point, and `hygieneInfoFn` shows what is at stake. It runs inside `hygienicLParen`, the parser for the opening parenthesis of parenthesized terms, tuples and type ascriptions, and the context it would leak holds the environment that the parser runs in.

The language server's file worker re-elaborates a file after each edit, so a closure that names the plain entry point keeps every edited version's elaboration alive. In one benchmark of repeated mid-proof edits, slean's worker then peaks at 904 MiB, against stock Lean's 611 MiB.

A walk over the worker's heap in a core dump shows the leak. After about 20 edits, 364 MiB are live; 77 MiB of them are reachable from the server's current snapshot, and 255 MiB hang off 9,436 `ParserContext` objects whose count is 1 and to which no heap object points. The remaining 32 MiB are not attributed.

A count of 1 with no heap referrer marks a reference that a stack slot, a global, foreign code or nothing at all holds, and small programs show which. With the plain entry point, running `Lean.Parser.hygieneInfo.fn` 1,000 times leaks 1,009 contexts, and parsing `(x)` with `runParserCategory` 1,000 times also leaks 1,009. Parsing `x`, `f x`, `x + y` or `fun x => x` leaks only 9, those of the test file's own commands. With the `_boxed` entry point, none of them leak.

With every closure pointing at its `_boxed` entry point, the worker's live Lean heap over 25 mid-proof edits, read after about 12 and about 24 edits, goes from 165 to 170 MiB, against 171 to 364 MiB with the plain entry points. Peak memory is 893 MiB against 1,006 MiB (stock Lean: 667–682 MiB).

What still grows is not live data but free memory inside the allocator: its segments grow from 84 to 109, holding 142 MiB of free pages, which the first deep dive's purge policy addresses.

A static check compares every closure that slean's Rust source declares over a compiled Lean function with the list of functions that have a `_boxed` variant, and flags a closure that names the plain entry point of such a function.

| Pattern three at a glance | |
|---|---|
| Input | the language server's file worker under repeated mid-proof edits |
| Symptom | peak memory 904 MiB against stock Lean's 611 MiB |
| Explanations to tell apart | free memory the allocator keeps, or live objects nobody releases |
| Distinguishing observation | a heap walk: 255 MiB live under contexts with count 1; probes leaking 1,009 contexts per 1,000 calls |
| Design | closures over borrowing functions use the `_boxed` entry point |
| Residual cost | free allocator pages, handled by the purge policy |

## Memory symptoms: live data, resident and mapped memory

Three numbers describe a process's memory, and each kind of bug tends to move them as the table shows:

| Quantity | A leak | Retained free pages | Copying |
|---|---|---|---|
| live data | grows | flat | flat |
| resident memory | often grows | can grow | may churn |
| mapped memory | can grow | can grow or stay | may churn |

A leak shows in live data, as it does with the plain entry points of pattern three, although it can fill spare resident memory without raising resident or mapped bytes.

Resident memory can also rise over flat live data for other reasons: touching more pages of a file that is already mapped, such as an imported module, raises it with no change in live data, mapped size or free blocks. Peak resident memory is a high-water mark, not current use.

So resident memory alone does not identify retained free pages. With the `_boxed` entry points, a separate census of the allocator does: its segments grow from 84 to 109 and hold 142 MiB of free pages.

Copying shows in profiles as array copying together with freeing, but a profile cannot tell the copies of an exclusive array that is growing from the copies of a shared one.

For arrays, the backbone's [`Array.markLinear` diagnostic](index.md#owned-and-borrowed-parameters-and-reset-and-reuse) can. It also makes the array exclusive if it is not, and its report points at the copy, not at the earlier line that created the extra owner.

## Ownership rules for Rust code

Compiled Lean code moves values instead of copying references, consumes closures when it applies them, and passes owned arguments to closures. Rust code that handles Lean's objects has to do the same, and the three patterns give four habits:

- **Move instead of cloning when the old owner is about to go away.** `take` a field out of an exclusive cell, update it and put it back.
- **Release a closure before running code that needs what it captured.**
- **Run synchronous steps over finished tasks inline**, so their values are never marked multi-threaded.
- **Point closures at entry points that own their arguments.**

## Sources

- Lean 4 v4.36.0:
  - [src/lake/Lake/Build/Trace.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Trace.lean): `BuildTrace`, `mix`; [src/lake/Lake/Build/Job/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Job/Basic.lean): `JobState`.
  - [src/Lean/Parser/Types.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Types.lean): `ParserState`, `SyntaxStack`, `adaptCacheableContextFn`; [src/Lean/Parser/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Basic.lean): `withPosition`; [src/Lean/Parser/Extra.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Extra.lean): `sepByIndent`; [src/Lean/Parser/Term.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Term.lean): `structInst`, `hygienicLParen`.
  - [src/Lean/Compiler/LCNF/ExplicitBoxing.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ExplicitBoxing.lean): `_boxed` variants; [src/runtime/object.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/object.cpp): `lean_array_push`, `lean_copy_expand_array`, `lean_task_map_core`.
  - [src/Lean/Compiler/LCNF/Passes.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/Passes.lean): the `saveImpure` pass and its trace class; the code for `collect` is stock Lean v4.36.0's, printed with `set_option trace.Compiler.saveImpure true`.
- slean:
  - [crates/slean-lake/src/build/trace.rs](https://github.com/vjeux/slean/blob/main/crates/slean-lake/src/build/trace.rs): `build_trace_mix` and its test; [crates/slean-lake/src/build/job_monad.rs](https://github.com/vjeux/slean/blob/main/crates/slean-lake/src/build/job_monad.rs): `zip_fold`, finished tasks.
  - [crates/slean-parser/src/safe/types.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/types.rs): `adapt_cacheable_context_fn`; [crates/slean-parser/tests/safe_units.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/tests/safe_units.rs): the closure test.
  - [crates/lean-obj/src/closure.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/closure.rs): `Closure::apply1`; [crates/lean-obj/src/obj.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/obj.rs): `make_mut`, `take`; [crates/slean-rt-core/src/object.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/object.rs): slean's `lean_array_push`.
  - [xtask/src/pap_check.rs](https://github.com/vjeux/slean/blob/main/xtask/src/pap_check.rs): the static check of closures over borrowing functions.
- Measurements, as reported in the commits that introduced each change: [d6881928b](https://github.com/vjeux/slean/commit/d6881928b) (moved trace fields and inline finished tasks), [591bbc65a](https://github.com/vjeux/slean/commit/591bbc65a) (`zip_fold`), [288086b71](https://github.com/vjeux/slean/commit/288086b71) (the parser state under `withPosition`) and [9b5160b2f](https://github.com/vjeux/slean/commit/9b5160b2f) (closures over borrowing functions).
