# How rc = 2 turns linear code quadratic

*Chapter 1, deep dive 3. Status: all three bugs fixed in slean's Rust code on Dec 13, 2026.*

A no-op build of Mathlib, in which every target is already up to date, made 40,276 copies of arrays longer than 3,000 elements when slean ran Lake's build functions; stock Lean made 5,729. Most of the difference came from one line of Rust:

```rust
let inputs = LArray::<Obj>::cast_ref(inputs).clone().push(t2.clone());   // before
```

The fix replaced it with two:

```rust
let inputs = LArray::<Obj>::from_obj(m.take(1));                          // after
m.set(1, inputs.push(t2).into_obj());
```

The difference is one owner. The first version kept a second owner of the array alive while it pushed, so the push could not write in place; the second moved the array out of its only owner first. This article works through three bugs of this kind. In none of them was a count wrong. Each count described the owners exactly; the code had kept an owner it did not mean to keep, or failed to release one. Two of the bugs turned linear work quadratic, and the third kept memory alive.

## What an extra owner costs

The backbone showed `lean_array_push`'s three cases: an exclusive array with room takes the new element in place; an exclusive full array moves its words into a new array of capacity 2·(capacity + 1); a shared array is copied, its current elements retained one by one, into an array whose capacity is 2·(capacity + 1) if the old capacity was less than 2·size + 1, and the old capacity otherwise. (A shared array of size 2 and capacity 4 is copied into capacity 10, although it had room.)

Take an array that starts empty with capacity 4 and push 10,000 numbers into it. If the array stays exclusive, it grows when its size reaches 4, 10, 22, 46, 94 and so on, and the eleven moves before it passes 10,000 elements shift 12,260 slots in total. Now suppose something keeps a second owner of the *current* array at every push. Push number k then copies the k − 1 elements already there, and the 10,000 pushes copy 0 + 1 + … + 9,999 = 49,995,000 slots, making 10,000 arrays besides the first. Those are copies of element words. Small numbers are immediates, so they have no count to update, and arrays are allocated without heartbeats, so none of this shows in the heartbeat count.

The condition matters. One extra owner of an *old* version forces only one copy: the next push copies that version into a new array, which is exclusive, and the pushes after it are in place again. Quadratic cost needs a second owner of the current array at every update.

Compiled Lean keeps such an accumulator exclusive without any help:

```lean
def collect (n : Nat) : Array Nat := Id.run do
  let mut acc := #[]
  for i in List.range n do
    acc := acc.push i
  return acc
```

In the code stock Lean v4.36.0 generates, the loop passes `acc` to `Array.push` as an owned argument, so each push consumes the only reference. The initial `#[]` is a closed constant with the persistent count 0, so the first push copies it (no elements, into an array of capacity 2), and every later push finds an exclusive array.

> **Figure 1.9 — One push, two counts** *(interactive)*
>
> - **Concept:** the same `push` writes one slot or copies the whole array, depending on whether the array is exclusive.
> - **Initial state:** a fresh empty array with capacity 4 and `m_rc = 1`, drawn as its header and slots, and a plot of slots moved or copied against pushes performed.
> - **Reader controls:** `Push` appends the next number; `Push 100` performs a hundred pushes. `Keep this version` gives the current array a second owner once, which forces the next push to copy it. A mode switch, `Keep every version`, gives the current array a second owner before every push. `Reset` restores the fresh array.
> - **Readouts:** size, capacity and count of the current array, the capacity following the runtime's rule (an exclusive full array grows to 2·(capacity + 1); a shared copy grows to that whenever capacity < 2·size + 1); existing slots moved or copied by the last push, not counting the new element; the running total; arrays allocated, including the first.
> - **Caption:** Exclusive pushes move slots only when the array is full, a staircase on the plot. `Keep this version` adds one step. `Keep every version` turns the staircase into a parabola.
> - **By hand:** 100 exclusive pushes move 4 + 10 + 22 + 46 + 94 = 176 slots and end with capacity 190, in 6 arrays. With every version kept, they copy 0 + 1 + … + 99 = 4,950 slots, in 101 arrays.

## Bug one: a build trace that copied its inputs

Lake, Lean's build system (Chapter 9), decides what to rebuild by comparing *traces*. A *build target* is something Lake can produce, such as a module's compiled files, and its trace summarizes everything the target was built from: a hash, a modification time and, for diagnostics, an array of the traces of its inputs. A *no-op build* is one in which every trace matches and nothing is rebuilt; it still computes every trace.

```lean
-- src/lake/Lake/Build/Trace.lean (Lean v4.36.0)
public structure BuildTrace where
  caption : String := ""
  inputs : Array BuildTrace := #[]
  hash : Hash
  mtime : MTime

public def mix (t1 t2 : BuildTrace) : BuildTrace where
  caption := t1.caption
  inputs := t1.inputs.push t2
  hash := Hash.mix t1.hash t2.hash
  mtime := max t1.mtime t2.mtime
```

A module's trace is built by mixing in input traces one at a time, often one per import. The trace being built is an *accumulator*: each `mix` takes it and returns the next version. Compiled by Lean, `mix` takes `t1` owned. When `t1` is exclusive, reset and reuse write the result into `t1`'s own cell, and if `t1.inputs` is exclusive too and has room, the push happens in place.

slean has a Rust version of Lake's build functions. Before the fix, its `mix` read:

```rust
// crates/slean-lake/src/build/trace.rs, before the fix (abridged)
pub fn build_trace_mix(t1: Obj, t2: Obj) -> Obj {
    let (caption, inputs, m1, h1) = fields(&t1);
    …
    let caption = LString::cast_ref(caption).clone();
    let inputs = LArray::<Obj>::cast_ref(inputs).clone().push(t2.clone());
    trace(caption, inputs.into_obj(), hash, mtime)
}
```

The function owns `t1`, and through it the `inputs` array. `inputs.clone()` takes a second reference while `t1` still holds the first, so the array has two owners at the moment of the push, which copies it. Only at the end of the function does `t1` go away and release the original. Every mix therefore copied the current inputs array, which is exactly the quadratic condition: a fold of n mixes copied 0 + 1 + … + (n − 1) trace references.

The fix makes the Rust code do what the compiled code does:

```rust
// crates/slean-lake/src/build/trace.rs (abridged)
pub fn build_trace_mix(t1: Obj, t2: Obj) -> Obj {
    let (_, _, m1, h1) = fields(&t1);
    let (_, _, m2, h2) = fields(&t2);
    let mtime = if mtime_cmp(m1, m2).is_le() { m2.clone() } else { m1.clone() };
    let hash = mix(h1, h2);
    let mut t = t1;
    let mut m = t.make_mut().expect("a BuildTrace is a structure");
    let inputs = LArray::<Obj>::from_obj(m.take(1));
    m.set(1, inputs.push(t2).into_obj());
    m.set(2, mtime);
    m.set_u64(0, hash);
    drop(m);
    t
}
```

Three facts combine here, and each can fail separately. `make_mut` gives in-place access to `t1`'s cell if the trace is exclusive; if it is shared, it first makes a shallow copy, which retains the copy's fields, the inputs array among them. `take(1)` then moves the cell's reference to the array into a local variable instead of cloning it. The push writes in place only if the array itself is exclusive at that point and has room; otherwise it grows or copies, as `lean_array_push` always does.

The regression test builds a trace whose inputs array has capacity 8, mixes two leaves into it, and checks that the final inputs array has the original address, two elements and the original caption. It then keeps a second owner of the result, mixes a third leaf, and checks that the kept trace still has two inputs while the new one has three, with the expected hash. (Equal addresses before and after are evidence of in-place growth here, with spare capacity and no other allocations in between; in general a freed address can come back, as the last deep dive of this chapter shows.)

Moving out instead of cloning had to happen in more than one place, and the first fix changed several things together: `mix`; `JobState.merge`, which now moves the first job state's log and trace instead of cloning them; the step that builds a module's import information, which now moves its fields; and the way a synchronous step over a finished task runs. That last change needs a two-job example. Say job A has finished with value `a`, and job B has finished with `b`. `A.zipWith f B` with `sync := true` combines them. Stock Lean's `lean_task_map_core` sees that the task is finished and runs the function at once on the calling thread, so a value that never passed through a worker thread reaches `f` still single-threaded, and exclusive if this job was its only owner. slean's version always handed the value through a thread-shared handle, which marks it multi-threaded, and a multi-threaded value is never exclusive, so every later update of it copied. The fix runs such a step at once, as the runtime does.

One structure still copied after that. `Mathlib.lean` imports about 7,000 modules, and Lake builds its import information with a chain of synchronous `zipWith` steps, one per import. As soon as one import's job was still running, its step ran as a task, every later step waited on that task, and each result arrived multi-threaded and was copied. The last fix, `zip_fold`, replaces a run of such steps with one job that waits for each job in import order and then runs the whole fold in one closure, with the accumulator exclusive throughout. It keeps the chain's meaning: if any job failed, the result is an error at position 0, and every job's state, its log included, is still merged.

| No-op Mathlib build | Wall time | Copies of arrays > 3,000 elements |
|---|---|---|
| stock Lean | 3.93–4.69 s | 5,729 |
| slean before the fixes | 8.21–8.95 s | 40,276 |
| `mix`, merge, import information and finished tasks, together | 5.44–6.24 s | 25,850 |
| all of the above plus `zip_fold` | 3.90–4.93 s | 5,722 |
| stock Lean, alternating with the previous row | 3.92–6.52 s | 5,729 |

*All rows: the same shared 166-core machine, Mathlib v4.36.0 with a populated build cache, all 18,249 jobs up to date; ranges over runs as reported in the commits; copies counted with a debugger breakpoint. Before the fixes, a profile put 17% of samples in `lean_copy_expand_array` and 16% in `lean_del_core_other`, which frees objects. slean's separate build engine (Chapter 9) does the same build in 1.60–1.67 s by a different path.* The selected Lake and package test suites passed, 139 of 139.

| Bug one at a glance | |
|---|---|
| Input | a no-op build of Mathlib through slean's Rust version of Lake's functions |
| Symptom | 8.21–8.95 s against 3.93–4.69 s; 40,276 large array copies against 5,729 |
| Explanations to tell apart | more work than Lake does, or the same work done by copying |
| Distinguishing observation | the copies, caught at a breakpoint, were pushes onto shared trace inputs |
| Fix | move fields out of exclusive cells; run synchronous steps over finished tasks inline; `zip_fold` |
| Residual cost | a trace with another owner still copies its inputs once, as in stock Lean |

## Bug two: the parser state under `withPosition`

Lean's parser is built from *parser combinators*, functions that take parsers and return new ones; `p >> q`, for example, runs `p` and then `q`. Every parser function takes a context `c`, which describes the input and does not change while it runs, and a state `s`, which it updates and returns:

```lean
-- src/Lean/Parser/Types.lean (Lean v4.36.0)
structure ParserState where
  stxStack : SyntaxStack := .empty
  lhsPrec  : Nat := 0
  pos      : String.Pos.Raw := 0
  cache    : ParserCache
  errorMsg : Option Error := none
  recoveredErrors : Array (String.Pos.Raw × SyntaxStack × Error) := #[]

structure SyntaxStack where
  private raw  : Array Syntax
  private drop : Nat
```

`pos` is the current position in the input, in bytes. Each piece of syntax a parser recognizes is pushed onto the *syntax stack*, and parser results are memoized in `cache`. The stack is three objects deep: the state record points to a `SyntaxStack` record, which points to the array `raw`. As long as all three are exclusive, a push writes in place.

The slow input was a long list of structure instances. A two-element example of its shape (illustrative):

```lean
def refs : List Entry := [
  { id := 1, title := "A", year := 2001, kind := .book, pages := 10, note := "" },
  { id := 2, title := "B", year := 2002, kind := .paper, pages := 12, note := "" }]
```

While the parser works through such a list, the syntax of the entries already parsed waits on the stack, so the stack grows with the list. The fields of each structure instance are parsed by `sepByIndent`, which wraps its parser in `withPosition`:

```lean
-- src/Lean/Parser/Basic.lean
def withPosition : Parser → Parser := withFn fun f c s =>
    adaptCacheableContextFn ({ · with savedPos? := s.pos }) f c s

-- src/Lean/Parser/Types.lean
def adaptCacheableContextFn (f : CacheableParserContext → CacheableParserContext) (p : ParserFn) : ParserFn := fun c s =>
  p { c with toCacheableParserContext := f c.toCacheableParserContext } s
```

In `withPosition`, `f` is the inner parser's function, `c` the context and `s` the state. The expression `{ · with savedPos? := s.pos }` is a function: given a context, it returns the same context with `savedPos?` set to the current byte position. Indentation-sensitive parsers later compare a token's column with the column of that saved position. The function mentions `s`, so Lean compiles it to a closure that *captures* the state: the state becomes one of the closure's fixed arguments, and the closure owns a reference to it. In compiled Lean the closure lives only briefly. `adaptCacheableContextFn` applies it with `lean_apply_1`, which consumes it: an exclusive closure is freed during the call, its fixed argument moves into the function, and the function reads `s.pos` and releases the state. By the time `p` runs, the state has one owner again.

slean's Rust version applied the closure through a method that borrows it:

```rust
// crates/lean-obj/src/closure.rs (abridged)
/// `f a`, allocating no argument vector (`lean_apply_1`).
pub fn apply1(&self, a: Obj) -> Obj {
    unsafe { Obj::from_raw(lean_apply_1(self.0.clone().into_raw(), a.into_raw())) }
}

// crates/slean-parser/src/safe/types.rs, before the fix
pub fn adapt_cacheable_context_fn(
    f: &lean_obj::closure::Closure,
    p: &lean_obj::closure::Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let cc = CacheableParserContext::from_obj(f.apply1(cacheable_of(c).clone().into_obj()));
    run(p, &with_cacheable(c, cc), s)
}
```

`apply1` hands `lean_apply_1` a clone, so the caller's closure, and the state it captured, stayed alive through `run(p, …)`. Inside every `withPosition`, the state record therefore had two owners. Follow the first push inside `p`. The state record is shared, so the update copies it shallowly, which retains its fields: now the `SyntaxStack` record has two owners, the old state and the new one. Updating the stack record copies it in turn, which gives `raw` two owners, and the push onto `raw` then copies the whole array, every piece of syntax on the stack. Later pushes inside the same `p` find the new copies exclusive and write in place. The first insert into the parser cache likewise copied the cache's table.

So each call of `withPosition` paid one copy of the stack and one of the cache. The next structure instance in the list makes a new call, capturing the new state, whose stack is longer by the entry just parsed, and pays again. A list of n entries therefore copied about n²/2 stack slots in all. A profile put 29% of samples in array copies made on the way to cache inserts, and 34% in `lean_del_core_other`, which freed the copies.

The fix takes `f` by value and drops it before `p` runs:

```rust
// crates/slean-parser/src/safe/types.rs (abridged)
pub fn adapt_cacheable_context_fn(
    f: lean_obj::closure::Closure,
    p: &lean_obj::closure::Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let cc = CacheableParserContext::from_obj(f.apply1(cacheable_of(c).clone().into_obj()));
    drop(f);
    run(p, &with_cacheable(c, cc), s)
}
```

The same change went into `adaptUncacheableContextFn`, and a documentation parser that kept a clone of the syntax stack alive through `run(p, …)` now keeps only the stack's size. The fix removes an unintended owner. A legitimate one, such as a parser that keeps the old state to backtrack to it, can still make an update copy.

| Entries | Stock Lean | slean before | slean after |
|---|---|---|---|
| 500 | 69 ms | 412 ms | 107 ms |
| 1,000 | 122 ms | 1.49 s | 210 ms |
| 2,000 | 243 ms | 5.55 s | 468 ms |
| 4,000 | 609 ms | 22.7 s | 929 ms |
| 8,000 | 1.23 s | not measured | 1.92 s |

*Parsing time as reported by Lean's profiler, for a list of six-field structure instances, on one machine whose core count the record does not give; "before" is slean's toolchain just before the change, "after" the same tree with it.* Each doubling of the input roughly quadrupled the time before the fix and roughly doubled it after, as for stock Lean. The whole 4,000-entry file, compilation included, went from 32.7 s to 11.0 s. A file in the test corpus with 152,000 such entries extrapolated to about nine hours of parsing alone; that is an extrapolation, not a measurement. Lists of subtypes `{ x // p }` were slow for the same reason, and lists of numerals, strings, tuples, anonymous constructors `⟨…⟩` and array literals were not.

The regression test has `f` capture a small test array and has `p` record that array's count while it runs. The test's own two references account for 2, so `p` sees 2 with the fix; before it, the closure's reference made 3. Lean's tests for structure instances, subtypes, `sepBy`, `withPosition`, indentation, `calc`, `do` notation and structures, 37 in all, pass unchanged.

> **Figure 1.10 — Who holds the parser state?** *(interactive)*
>
> - **Concept:** a closure that captures the state makes the first update under it copy three levels, the state record, the stack record and the raw array, and each new capture of a longer stack pays again.
> - **Initial state:** a list of 4 entries to parse; a parser state, its `SyntaxStack` record and its `raw` array, all with `m_rc = 1`, the array empty with spare capacity for every push of the model; the cache drawn but not modeled. In this model each entry leaves one node on the stack (the real stack also holds separators). Two columns: compiled Lean, and slean before the fix.
> - **Reader controls:** `Step` advances both columns through the same events for the next entry: capture the current state in a new closure, apply the closure, push the entry's node inside `p`, and finish the entry, which releases whatever still holds the old state. `Reset`.
> - **Readouts:** the count of each of the three objects; whether the closure is alive; which levels the push copied; stack slots copied so far.
> - **Caption:** In compiled Lean the closure is gone before `p` runs, and every push writes in place. Before the fix the closure is alive during `p`: the push copies the state record, then the stack record, then the array, and the next entry captures the new, longer state and pays again.
> - **By hand:** for 4 entries the old version copies 0 + 1 + 2 + 3 = 6 stack slots; for n entries, n(n − 1)/2.
> - **Test annotation:** the regression test's probe records 2 references with the fix and 3 without. Those are counts of a captured test array, not of a parser state.

| Bug two at a glance | |
|---|---|
| Input | a list of structure instances; 4,000 entries took 22.7 s to parse |
| Symptom | parsing time growing about fourfold per doubling of the list |
| Explanations to tell apart | slow parsing of each entry, or copying that grows with the list |
| Distinguishing observation | the profile: array copies on the cache-insert path, and the freeing of those copies |
| Fix | release the closure before running the inner parser |
| Residual cost | 929 ms against stock Lean's 609 ms at 4,000 entries |

## Bug three: closures that pointed at the borrowing entry point

The third bug kept memory alive. It concerns `hygieneInfoFn`, a parser function whose compiled code borrows its context argument: it reads the context, and its caller keeps the duty to release it. The backbone explained why a closure cannot point at such a function directly. A closure is a value, and whoever later applies it passes every argument owned, so a closure over a borrowing function must point at its `_boxed` variant, an ordinary compiled entry point that takes every argument owned, calls the original and then releases the arguments the original only borrowed. In the style of the C that Lean emits (illustrative):

```c
// illustrative
lean_object* l_hygieneInfoFn(b_lean_obj_arg c, lean_obj_arg s);        // borrows c

lean_object* l_hygieneInfoFn___boxed(lean_obj_arg c, lean_obj_arg s) {  // owns c
    lean_object* r = l_hygieneInfoFn(c, s);
    lean_dec(c);
    return r;
}
```

A closure that points at the plain entry point instead receives an owned `c` at each application, passes it to a function that only borrows it, and never releases it. Each affected application leaks one reference per borrowed parameter.

Six closures that slean's Rust code built over compiled Lean functions made this mistake: two in the parser, over `hygieneInfoFn` and `eoiFn`, which borrow the parser context, and four in the elaborator, over `withInfoHole`'s inner function and three notation helpers that borrow the macro context (`expandNotationItemIntoSyntaxItem`, `expandNotationItemIntoPattern` and `mkUnexpander`). The damage came from `hygieneInfoFn`. It runs inside `hygienicLParen`, the parser for the opening parenthesis of parenthesized terms, tuples and type ascriptions, and the context it leaked holds the environment that the parser runs in. The language server's file worker re-elaborates a file after each edit, so this kept every edited version's elaboration alive: in one benchmark of repeated mid-proof edits, slean's worker peaked at 904 MiB against stock Lean's 611 MiB.

The evidence came from a walk over the worker's heap in a core dump. After about 20 edits, 364 MiB were live. Of those, 77 MiB were reachable from the server's current snapshot and 255 MiB hung off 9,436 `ParserContext` objects whose count was 1 and to which no heap object pointed; the remaining 32 MiB were not attributed. A count of 1 with no heap referrer suggests a leaked reference without proving one, since a stack slot, a global or foreign code could own such an object. Small programs established the cause. Running `Lean.Parser.hygieneInfo.fn` 1,000 times leaked 1,009 contexts before the fix and none after it. Parsing `(x)` with `runParserCategory` 1,000 times also leaked 1,009 before and none after, while parsing `x`, `f x`, `x + y` or `fun x => x` leaked only 9 before, those of the test file's own commands, and none after.

The fix pointed each closure at its `_boxed` entry point. Over 25 mid-proof edits, the worker's live Lean heap, read after about 12 and about 24 edits, went from 171 → 364 MiB before the fix to 165 → 170 MiB after it, and peak memory fell from 1,006 MiB to 893 MiB, against stock Lean's 667–682 MiB. What still grew was not live data but free memory inside the allocator: its segments grew from 84 to 109, holding 142 MiB of free pages, which the first deep dive's purge policy addresses. A static check now compares every closure that slean's Rust source declares over a compiled Lean function with the list of functions that have a `_boxed` variant. It catches this mistake in the declarations it recognizes; it does not prove every closure correct.

| Bug three at a glance | |
|---|---|
| Input | the language server's file worker under repeated mid-proof edits |
| Symptom | peak memory 904 MiB against stock Lean's 611 MiB |
| Explanations to tell apart | free memory the allocator keeps, or live objects nobody releases |
| Distinguishing observation | a heap walk: 255 MiB live under contexts with count 1; probes leaking 1,009 contexts per 1,000 calls |
| Fix | closures over borrowing functions use the `_boxed` entry point |
| Residual cost | free allocator pages, handled by the purge policy |

## Reading the symptoms

Three numbers describe a process's memory. Each kind of bug tends to move them as the table shows, but these are possible symptoms, not identifying tests:

| Quantity | A leak | Retained free pages | Copying |
|---|---|---|---|
| live data | grows | flat | flat |
| resident memory | often grows | can grow | may churn |
| mapped memory | can grow | can grow or stay | may churn |

A leak shows in live data, as it did before bug three's fix, although it can fill spare resident memory without raising resident or mapped bytes. Resident memory can also rise over flat live data for other reasons: touching more pages of a file that is already mapped, such as an imported module, raises it with no change in live data, mapped size or free blocks. After bug three's fix, what identified retained free pages was not resident memory alone but a separate census of the allocator, whose segments had grown from 84 to 109 and held 142 MiB of free pages. Peak resident memory is a high-water mark, not current use. Copying shows in profiles as array copying together with freeing, but a profile cannot tell the copies of an exclusive array that is growing from the copies of a shared one. For arrays, Lean's `Array.markLinear` can: it makes the array exclusive if it is not and marks it, and with `LEAN_ABORT_ON_NONLINEAR` set, a later copy of a marked array because it was shared reports the copy and ends the process. The report points at the copy, not at the earlier line that created the extra owner.

## The common thread

Compiled Lean code moves values instead of copying references, consumes closures when it applies them, and passes owned arguments to closures. Rust code that handles Lean's objects has to do the same, and these bugs suggest four habits:

- **Move instead of cloning when the old owner is about to go away.** `take` a field out of an exclusive cell, update it and put it back.
- **Release a closure before running code that needs what it captured.**
- **Run synchronous steps over finished tasks inline**, so their values are never marked multi-threaded.
- **Point closures at entry points that own their arguments.**

In every case the count described the live owners correctly. The error was keeping an owner the code did not need, or failing to release one it had been given.

## Sources

- Lean 4 v4.36.0: `src/lake/Lake/Build/Trace.lean` (`BuildTrace`, `mix`), `src/lake/Lake/Build/Job/Basic.lean` (`JobState`), `src/Lean/Parser/Types.lean` (`ParserState`, `SyntaxStack`, `adaptCacheableContextFn`), `src/Lean/Parser/Basic.lean` (`withPosition`), `src/Lean/Parser/Extra.lean` (`sepByIndent`), `src/Lean/Parser/Term.lean` (`structInst`, `hygienicLParen`), `src/Lean/Compiler/LCNF/ExplicitBoxing.lean` (`_boxed` variants), `src/runtime/object.cpp` (`lean_array_push`, `lean_copy_expand_array`, `lean_task_map_core`). The code for `collect` was printed by stock Lean v4.36.0 with `set_option trace.Compiler.saveImpure true`.
- slean: `crates/slean-lake/src/build/trace.rs` (`build_trace_mix` and its test), `crates/slean-lake/src/build/job_monad.rs` (`zip_fold`, finished tasks), `crates/slean-parser/src/safe/types.rs` (`adapt_cacheable_context_fn`), `crates/slean-parser/tests/safe_units.rs` (the closure test), `crates/lean-obj/src/closure.rs` (`Closure::apply1`), `crates/lean-obj/src/obj.rs` (`make_mut`, `take`), `crates/slean-rt-core/src/object.rs` (slean's `lean_array_push`), `xtask/src/pap_check.rs` (the static check).
- Measurements, as reported in the commits that made the fixes, all on Dec 13, 2026: the in-place trace mixes and finished tasks (d6881928b), the folded job chains (591bbc65a), the parser state under `withPosition` (288086b71) and the closures over borrowing functions (9b5160b2f).
