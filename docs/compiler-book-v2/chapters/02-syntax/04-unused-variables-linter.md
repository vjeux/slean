# Range memos and stack search in the unused-variables linter

*Chapter 2, deep dive 4. Status: on.*

After a command is elaborated, Lean's linters read its syntax tree again. The unused-variables linter is the one that reads it most often: for every local variable it might report, it searches the command's tree for the variable's declaration and asks each node it passes where in the source that node lies.

Each question is cheap. The linter asks so many of them that, on a command with hundreds of local bindings, linting can cost as much as elaborating. This article covers two remedies: a memo of node ranges that lives for one run of the linter, and a stack search that does not copy its path.

## How the linter finds a declaration

For each candidate variable, the linter needs the *syntax stack* of its declaration: the path of nodes from the command's root down to the identifier, which tells it, for example, whether the variable is a pattern variable or a binder of a `fun`. It gets the path from `Syntax.findStack?`:

```lean
-- Lean 4 (stock): src/Lean/Linter/UnusedVariables.lean, abridged
      let some ((id', _) :: stack) := cmdStx.findStack? (·.getRange?.any (·.includes range))
```

`findStack?` descends only into children whose range contains the declaration's range. It answers that question with `getRange?`, which computes a node's range from its first and last tokens, walking down to the last one. For a node that spans most of the command, that walk is long.

The linter calls `findStack?` once per candidate variable. If a candidate comes from a macro expansion, it also runs `findStack?` over the expansion's output. Every call asks the ranges of every node on its way down again. On a command with n bindings nested inside one another, the n searches pass through O(n) nodes each, and each range computation walks to a node's last token.

## A memo of node ranges for one run

A node's range is a function of the node alone, so one run of the linter can compute it once. slean keeps two memos for the run, one for syntax nodes and one for the ranges of the elaborator's info nodes:

```rust
// slean (Rust): crates/slean-linter/src/unused_variables.rs
struct RangeMemo(std::cell::RefCell<lean_obj::PtrMap<Syntax, Option<(usize, usize)>>>);

impl RangeMemo {
    fn get(&self, stx: &Syntax) -> Option<(usize, usize)> {
        if let Some(r) = self.0.borrow().get(stx) {
            return *r;
        }
        let r = get_range(stx).map(|r| range_pos(&r));
        self.0.borrow_mut().insert(stx.clone(), r);
        r
    }
}
```

The memo is keyed by node identity, and it is a `PtrMap`, so each entry holds a reference to its node ([Chapter 1](../01-objects/04-aba-ptrmap.md#ptrmap-and-ptrset)). Every node the linter sees belongs to the command's syntax tree or to an info tree, and both outlive the run, so even a bare address would name the same node throughout. Holding the node makes that true by construction, whatever the caller does.

> **Core invariant:** a cached range belongs to the node object it was computed from, and the memo keeps that object alive, so a hit always returns that node's own range.

The memos are dropped when the run ends, so they hold nothing across commands.

## Stack search with one backtracking vector

`findStack?` builds its result while it descends. Lean prepends each node to an immutable list before descending into a child:

```lean
-- Lean 4 (stock): src/Lean/Syntax.lean, Syntax.findStack?.go
  go (stack : Syntax.Stack) (stx : Syntax) : Option Syntax.Stack := Id.run do
    if accept stx then
      return (stx, 0) :: stack  -- the first index is arbitrary as there is no preceding element
    for i in *...stx.getNumArgs do
      if visit stx[i] then
        if let some stack := go ((stx, i) :: stack) stx[i] then
          return stack
    return none
```

In Lean, `(stx, i) :: stack` costs one cell, because the new list shares its tail. The obvious Rust translation stores the path in a vector, and a vector cannot share its prefix: building the path for each visited child copies the whole vector, and each copied element takes a reference on its node. A search at depth d then copies d elements per step, and the search becomes quadratic in the depth.

slean keeps a single vector. It pushes a node before descending into a child and pops it when nothing under that child is accepted:

```rust
// slean (Rust): crates/slean-data/src/vocab/syntax.rs, find_stack_go, abridged
    for i in 0..num_args(stx) {
        let a = arg(stx, i);
        if visit(&a) {
            stack.push((stx.clone(), i));
            if find_stack_go(visit, accept, stack, &a) {
                return true;
            }
            stack.pop();
        }
    }
```

When the search succeeds, the vector holds the path from the root, and it is converted once into the innermost-first list that Lean's callers expect.

## Measured effect

The workload is a generated command of 600 `let` and 300 `have` bindings, run without a heartbeat limit, whose 600 unused-variable warnings are identical to stock Lean's.

| Change | Instructions | Lean's profiler, linting |
|---|---|---|
| without the range memos | 148.15 G | 7.61 s |
| with the range memos | 123.82 G | 2.91 s |
| with the memos and the single-vector search | 116.56 G | not reported |
| stock Lean v4.36.0 | 132.19 G | 5.01 s |

*Same machine, builds with and without each change.*

The memos remove 16.4% of the command's instructions, and the single-vector search a further 5.9%.

## Rules for repeated tree queries

- **Memoize per-node facts for the duration of one pass**, keyed by node identity, with each entry holding its node.
- **Translate shared-tail lists into one backtracking vector**, not a vector copied per step: the list's prepend is constant time only because its tail is shared.

## Sources

- Lean 4 v4.36.0: [src/Lean/Linter/UnusedVariables.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Linter/UnusedVariables.lean) and [src/Lean/Syntax.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Syntax.lean) (`findStack?`).
- slean: [crates/slean-linter/src/unused_variables.rs](https://github.com/vjeux/slean/blob/main/crates/slean-linter/src/unused_variables.rs) (`RangeMemo`, the info-range memo) and [crates/slean-data/src/vocab/syntax.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/vocab/syntax.rs) (`find_stack_go`, `find_stack_by`).
- Measurements, as reported in commits [ab3f4110](https://github.com/vjeux/slean/commit/ab3f4110) (range memos), [01d79bba](https://github.com/vjeux/slean/commit/01d79bba) (single-vector search) and [3f42d50a](https://github.com/vjeux/slean/commit/3f42d50a) (memos that hold their nodes).
