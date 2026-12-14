# Formatter and parenthesizer combinators

*Chapter 2, deep dive 3. Status: on. Parenthesizing and formatting are still slower than in stock Lean; the measured times are given below.*

Lean prints terms in three stages. The *delaborator* turns an elaborated term back into syntax. The *parenthesizer* inserts the parentheses that precedence requires. The *formatter* turns the syntax into a `Format`, a document with groups and line breaks that is finally laid out to a width.

Most formatters and parenthesizers are not written by hand. For a parser built from combinators that have a registered formatter and parenthesizer, Lean's parser compiler derives both from the parser's own definition ([the backbone](index.md#extending-the-grammar-at-elaboration-time)). Combinators register theirs with `@[combinator_formatter c]` and `@[combinator_parenthesizer c]`, and a node kind the compiler cannot handle gets a hand-written one through the `formatter` and `parenthesizer` attributes.

## Formatters derived from parsers

A formatter walks the syntax tree from right to left, pushing one `Format` piece per token onto a stack, and the combinators mirror the parser's. Sequencing is a good example: the parser for `p >> q` runs `p` then `q`, so its formatter runs `q`'s formatter and then `p`'s.

The walk uses a *traverser*, a zipper over the syntax tree:

```lean
-- Lean 4 (stock): src/Lean/Syntax.lean, Syntax.Traverser, abridged
structure Traverser where
  cur     : Syntax
  parents : Array Syntax
  idxs    : Array Nat
…
def down (t : Traverser) (idx : Nat) : Traverser :=
  if idx < t.cur.getNumArgs then
    { cur := t.cur.getArg idx, parents := t.parents.push <| t.cur.setArg idx default, idxs := t.idxs.push idx }
…
def up (t : Traverser) : Traverser :=
  if t.parents.size > 0 then
    let cur := if t.idxs.back! < t.parents.back!.getNumArgs then t.parents.back!.setArg t.idxs.back! t.cur else t.parents.back!
    { cur := cur, parents := t.parents.pop, idxs := t.idxs.pop }
```

Moving down stores the parent with the child's slot cleared, and moving up writes the child back. In stock Lean's `up`, `t.parents.back!` reads the parent while `t.parents` still holds it, so the parent has two owners when `setArg` runs, and `setArg` copies the parent's argument array. This happens even when the traverser itself is exclusive.

## Where parentheses are needed

The delaborator produces trees without parentheses: `a * (b + c)` comes out as a `«term_*_»` node whose right child is a `«term_+_»` node. The tree is unambiguous, but its text would not be. The parenthesizer decides, for every node produced by a Pratt parser call `p prec`, whether the text would parse back to the same tree.

A node needs parentheses in two cases:

1. **Its own precedence is too low.** The node's leading parser, or any trailing parser in it, has a precedence below `prec`. Without parentheses, `p prec` could not have produced it.
2. **It would swallow what follows.** The trailing parser that parses the input to the right of the node has a precedence of at least `prec`. Without parentheses, `p prec` would have continued and absorbed that input into the node.

The first case decides `a * (b + c)`. The right operand of `*` is parsed at precedence 71, and the `+` node's precedence is 65, so it must be wrapped. In `a + b * c`, the right operand of `+` is parsed at 66 and the `*` node's precedence is 70, so no parentheses appear.

The second case decides `(fun x => x) y`. A lambda's body is parsed at precedence 0, and application continues any term, so without parentheses the text `fun x => x y` would read `x y` as the body.

The parenthesizer gathers what it needs in one traversal, right to left, so that the parser to the right of a node is known when the node is visited. For each Pratt call it records the lowest precedence of any parser inside it and the precedence of the trailing parser that follows it.

**Figure 2.8 — Parenthesization of `a * (b + c)` and `a + b * c`**

The same two operators, nested both ways: only the lower-precedence child of the higher-precedence operator is wrapped.

<!-- figure-spec
kind: static
shows: two trees side by side, each node labeled with its precedence (+ 65, * 70) and each child edge labeled with the precedence its operand is parsed at (left p, right p+1); the edge where node precedence < required precedence highlighted, with the resulting text below each tree.
data: «term_*_» a («term_+_» b c): right edge requires 71, child has 65 → "a * (b + c)". «term_+_» a («term_*_» b c): right edge requires 66, child has 70 → "a + b * c".
check: exactly one pair of parentheses in the first text, none in the second.
-->

## Copies in the traversal and the format stack

The traverser and the format stack live in the formatter's state, and every move or push is a functional update of that state. Two kinds of copy can creep in:

- **Parent copies on the way up.** A parent that still has a second owner when its child is written back is copied, at a cost proportional to its number of children. For a node of fixed small arity this is a constant per step, but for a node with thousands of children, each return to it copies all of them, and visiting every child is quadratic in the node's width.
- **Stack and traverser clones.** An implementation that clones the traverser or the format stack around each update creates a second owner each time, so every move or push copies what it touches.

slean updates the traverser and the stack with the take-out pattern of the [first deep dive](01-parser-state-updates.md#take-out-updates). Its `up` pops the parent off the exclusive `parents` array first, so the parent has a single owner when the child is written into it:

```rust
// slean (Rust): crates/slean-data/src/vocab/syntax.rs, the traverser's up, abridged
    let parent = parents.make_mut().pop().unwrap_or_else(Syntax::missing);
    idxs.make_mut().pop();
    let cur = if i < num_args(&parent) {
        set_arg(parent, i, cur)
    } else {
        parent
    };
    Traverser::mk(cur, parents, idxs)
```

| Workload | slean, copying traversal and stack | slean, in-place | Stock Lean |
|---|---|---|---|
| `lake translate-config lean` on a 20,000-key `[leanOptions]` file | 734.5 G, 184.1 s | 46.9 G, 6.85 s | 125.9 G, 14.9 s |
| `pp_wide_syntax.lean` (very wide syntax nodes) | 19.67 G, 3.49 s | 9.51 G, 1.54 s | 5.41 G, 1.25 s |

*User-mode instructions and wall time on an AMD EPYC Genoa machine. The wall times were taken on a busy machine, so the instruction counts are the more reliable comparison. The translated configuration is byte-identical to stock Lake's.*

On the configuration file, slean with the in-place traversal executes fewer instructions than stock Lean; on very wide syntax nodes it still executes more.

## Closure application per combinator

A derived formatter is a tree of combinators, and each combinator is a closure. Running a formatter the straightforward way does two kinds of work that do not depend on the input:

1. It builds the closure tree, and every name and string literal in it, each time the formatter runs.
2. It applies each closure through Lean's generic application path, which builds an argument array, takes a reference on each context argument, goes through `lean_apply_m` and the closure's entry point, and allocates and decodes a result value.

Compiled Lean avoids the first cost for *closed* terms, those that capture no variable of the enclosing function: the compiler extracts them into constants (`_closed_N`) that are built once. A formatter argument that mentions none of the enclosing formatter's parameters is such a term.

## Closed combinator trees as statics

slean's generated formatters make closed arguments, names and strings into statics (`PP_C…`, `PP_N…` and `PP_S…`), built once per process. Sequencing is inlined, right side first:

```rust
// slean (Rust): crates/slean-grammar/src/gen_pp/level.rs
pub fn level_num_formatter(m: &mut FormatterM<'_>) -> Result<(), Exception> {
    {
        crate::gen_pp::extra::num_lit_formatter(m).map(drop)?;
        slean_pp::entries::check_prec_formatter(m).map(drop)
    }
}
```

Each closed closure is registered with the plain Rust function it wraps, keyed by the closure's address. Running a formatter checks the registry first and calls the function directly:

```rust
// slean (Rust): crates/slean-pp/src/formatter.rs
pub fn run(m: &mut FormatterM<'_>, f: &Closure) -> FResult<Obj> {
    if let Some(d) = crate::direct::formatter(f.as_obj()) {
        return d(m).map(|()| Obj::boxed(0));
    }
    f.call(m, Vec::new()).map_err(Exception::from_obj)
}
```

The registry is a global map from address to function, with a per-thread copy so that repeated lookups take no lock. A direct call builds no argument array, takes no references on the context, skips the application trampoline, and allocates and decodes no `EST.Out` result object; the wrapper returns the immediate `box(0)` as the unit value.

The generated grammars contain 3,884 such statics: 1,374 in the term grammar, 1,146 in the command grammar, 560 in `do` notation, 326 in the `syntax` grammar, and the rest in smaller grammars.

> **Core invariant:** a registered closure is persistent, a static that is never freed, so its address names the same closure for the life of the process, and its direct function is that closure's body.

Closures that capture a parameter of the enclosing formatter still have to be built per run, and are applied the generic way.

## Measured cost of combinator calls

Lean's pretty-printing benchmark runs `ppExpr` and `Format.pretty` over 80 types, eight rounds, three interleaved runs per side:

| Phase | Closures built and applied per run | Closed statics and direct calls | Stock Lean |
|---|---|---|---|
| parenthesize | 2,157 / 2,160 / 2,391 ms | 1,432 / 1,477 / 1,410 ms | 480 ms |
| format | 4,335 / 4,311 / 4,759 ms | 2,334 / 2,392 / 2,319 ms | 1,000 ms |

The whole process drops from 74.07 G to 54.44 G instructions (−26.5%), and a formatter-only run of 16 rounds from 69.53 G to 40.02 G (−42.4%). The output of `ppExpr` at widths 100 and 40 over the same 80 types, 467,300 bytes, is byte-identical to stock Lean's.

## Name unresolution in the delaborator

The delaborator has its own hot spot. To print a constant, it must find the shortest name that resolves to that constant in the current context, given the open namespaces and local variables. Lean answers this from scratch for every occurrence of every constant it prints, with `unresolveNameGlobalAvoidingLocals?`, at a few hundred resolver steps per answer.

The answer is a function of seven inputs: the environment, the local context, the options, the current namespace, the open declarations, the name and the `fullNames` option. The resolution it runs logs nothing and writes no state. slean caches it at two levels, with different keys and lifetimes.

1. **A memo for one delaboration.** The key holds the identities of the first five inputs, the name's hash and `fullNames`; a lookup also compares the name itself for equality. Each entry holds an owning reference to each of the five objects, so no address in its key can be reused while the entry lives. The table belongs to the outermost `delabCore` call, nested calls included, and is cleared when that call returns.
2. **Global facts across delaborations.** The answers of `resolveGlobalName` and the reverse aliases depend only on the environment, the options, the namespace and the open declarations, so a per-thread cache keeps them for as long as those four objects are the same, holding a reference to each. The check against the local context still runs on every call. A local context containing auxiliary declarations, such as a `let rec` being defined, takes Lean's ordinary path instead.

> **Core invariant:** a memo hit charges the heartbeats that the answer's first computation took, so every command's heartbeat count is the one it would have without the memo.

The first level takes the benchmark's delaboration phase from about 5.6 s to 4.5 s; the second, from 4,568 ms to 2,050 ms, against stock Lean's 2,165 ms, with byte-identical output.

## Parenthesizer and formatter time compared with stock Lean

With these changes, the benchmark's phases take about 1.2 s to parenthesize against Lean's 0.47 s, 1.9 s to format against 1.0 s, and 2.05 s to delaborate against 2.17 s.

The remaining difference in the first two phases has not been attributed by measurement. Two costs of the kind removed above are known to remain: combinators that capture parameters are still built and applied as closures, and the parenthesizer's traversal still copies some nodes.

## Rules for combinator-heavy code

- **Build closed closures once.** A closure that captures nothing can be a static; build it at first use and keep it for the life of the process.
- **Call known closures directly.** Keyed by a persistent closure's address, a direct-call table replaces generic application with a plain function call.
- **Keep zippers exclusive, and pop before writing back.** A parent that still has a second owner when its child is written into it is copied, and on a wide node that copy repeats for every child.

## Sources

- Lean 4 v4.36.0: [src/Lean/ParserCompiler.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/ParserCompiler.lean) (deriving formatters and parenthesizers), [src/Lean/PrettyPrinter/Formatter.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Formatter.lean), [src/Lean/PrettyPrinter/Parenthesizer.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Parenthesizer.lean), [src/Lean/PrettyPrinter/Delaborator/Basic.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Delaborator/Basic.lean) and [src/Lean/Syntax.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Syntax.lean) (`Syntax.Traverser`).
- slean:
  - [crates/slean-grammar/src/gen_pp/level.rs](https://github.com/vjeux/slean/blob/main/crates/slean-grammar/src/gen_pp/level.rs) and [crates/slean-grammar/src/gen_pp/term.rs](https://github.com/vjeux/slean/blob/main/crates/slean-grammar/src/gen_pp/term.rs): generated formatters and their statics.
  - [crates/slean-pp/src/direct.rs](https://github.com/vjeux/slean/blob/main/crates/slean-pp/src/direct.rs): the direct-call registry; [crates/slean-pp/src/formatter.rs](https://github.com/vjeux/slean/blob/main/crates/slean-pp/src/formatter.rs) and [crates/slean-pp/src/parenthesizer.rs](https://github.com/vjeux/slean/blob/main/crates/slean-pp/src/parenthesizer.rs).
  - [crates/slean-data/src/vocab/syntax.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/vocab/syntax.rs): the traverser.
  - [crates/slean-pp/src/delab_memo.rs](https://github.com/vjeux/slean/blob/main/crates/slean-pp/src/delab_memo.rs) and [crates/slean-pp/src/unresolve.rs](https://github.com/vjeux/slean/blob/main/crates/slean-pp/src/unresolve.rs): name unresolution.
- Measurements, as reported in the commits that introduced each mechanism: [fec6866e3](https://github.com/vjeux/slean/commit/fec6866e3) (in-place traversal and format stack), [1ad1fb149](https://github.com/vjeux/slean/commit/1ad1fb149) (closed statics and direct calls), [b220d7038](https://github.com/vjeux/slean/commit/b220d7038) and [ebf8c163f](https://github.com/vjeux/slean/commit/ebf8c163f) (name unresolution).
