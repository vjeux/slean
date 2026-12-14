# Name resolution and builtin attribute tables

*Chapter 3, deep dive 4. Status: on.*

Every identifier the elaborator meets is resolved against the environment: `simp` might mean `Lean.Parser.Tactic.simp`, a local variable, a private declaration of this file or of a module imported with `import all`. Resolution is not one lookup but a search over candidates, and some files spend most of their time in it.

This article covers four costs in that search, and one at startup, the registration of builtin attributes. In each case the remedy keeps Lean v4.36.0's answers and order and removes work that cannot change them.

## The candidates for one identifier

Resolving a global name in Lean v4.36.0 builds one candidate per enclosing namespace, per open declaration and per way of splitting the identifier into a name and a chain of projections. Each candidate is then tested in several forms:

1. as written, with `containsDeclOrReserved`;
2. as a private name of the current module;
3. under the module system, as a private name of each module imported with `import all`.

```lean
-- Lean 4 (stock): src/Lean/ResolveName.lean, resolvePrivateName, abridged, comments omitted
private partial def resolvePrivateName (env : Environment) (opts : Options) (declName : Name) : Option Name := do
  guard (!env.isExporting || backward.privateInPublic.get opts)
  if containsDeclOrReserved env (mkPrivateName env declName) then
    return mkPrivateName env declName
  guard <| env.header.isModule
  env.header.importAllModules.findSome? fun i => do
    let n := mkPrivateNameCore i.module declName
    guard <| containsDeclOrReserved env n
    …
```

A candidate that is not found among the current branch's constants is also tested with `isReservedName`, which runs the registered *reserved-name predicates*, the functions that recognize names such as equation lemmas, congruence theorems and matcher equations, which are created on demand when first used. `isReservedName` stops at the first predicate that holds.

## Private names without building user names

When the kernel's maps miss a candidate, `containsDeclOrReserved` ends in a search of the environment's asynchronously added constants, which are indexed in a trie by their *user name*, the name without the private prefix. For a private candidate, the lookup built that user name, one new name object per component, and then built both user names again to compare them.

slean reads the components after the private prefix in place and compares two user names component by component from the end, without building either. The trie and the answers are the same. On Lean's parser and macro benchmark, whose profile had name resolution at 22% of the file and `resolvePrivateName` at 12.4%, this took the file from 125.97 G to 121.73 G instructions (−3.4%).

## Reserved-name predicates over borrowed arguments

Each predicate is a closure, and applying a closure passes its arguments owned: a reference taken on the environment and on the name, and a boxed result. Once the environment is shared with tasks, its count is multi-threaded and each of those updates is atomic. Most predicates only compare the last component of the name with a fixed suffix, so the application costs more than the test. In a profile of the same benchmark, these calls took 5.8% of all instructions.

Each builtin predicate implemented in Rust registers a second form that takes its arguments borrowed, keyed by the closure's function. `isReservedName` builds, once per predicate array, a plan of which entries have such a form, calls those directly, and applies every other closure as before:

```rust
// slean (Rust): crates/slean-env/src/resolve_name.rs, reserved, abridged
    let plan = predicate_plan(ps);
    ps.iter().zip(plan.iter()).any(|(p, fast)| match fast {
        Some(f) => f(env, n),
        None => {
            Closure::cast_ref(p)
                .apply2(env.clone().into_obj(), n.clone().into_obj())
                .unbox()
                == Some(1)
        }
    })
```

> **Core invariant:** the same predicates run in the same order with the same answers; a borrowed form is used only for a closure over the exact function it was registered for.

The benchmark fell from 121.736 G to 118.798 G instructions (−2.4%).

## Global resolutions behind `globalDeclFound`

Lean v4.36.0's `resolveLocalName`, which looks an identifier up among the local variables, runs a full global resolution for every prefix of every identifier that is not a local. It does so only to set one flag, `globalDeclFound`, which decides whether auxiliary declarations, such as a `let rec` being defined, are skipped for longer projection chains. Later Lean versions remove the flag.

The flag changes the answer only in one situation. Skipping auxiliary declarations changes the local lookup's result only when, without skipping, the lookup would return an auxiliary declaration; otherwise both return the latest matching ordinary declaration, or none. slean therefore runs the prefixes' global resolutions only when such an answer needs the flag, in Lean's order and up to the first one that finds a declaration. A global resolution with logging disabled does not change the resolution result, so the answer is Lean's.

## A memo per scope

A file resolves the same identifiers again and again in the same scope. slean keeps, per thread, the answers of global resolution for the four most recent scopes. A scope is everything the answer depends on:

- the environment's `base`, `serverBaseExts`, `checked` and `asyncConstsMap` fields, held and compared by identity;
- whether the environment is exporting;
- the current namespace and the open declarations, held;
- the option `backward.privateInPublic`.

The memo is bypassed in two cases: while the reads of a query are being recorded, and while any reserved-name predicate is Lean code rather than a builtin with a borrowed form, because such a predicate could read anything.

On a 7,617-line file with 22 `import all`s, which spends most of its time resolving names in stock Lean too:

| | Wall time | User time | Instructions |
|---|---|---|---|
| Lean v4.36.0 | 21.1–23.1 s | 74–77 s | 299 G |
| slean, every prefix resolved | 12.5–12.6 s | 40–44 s | 210 G |
| resolutions deferred | not measured | not measured | 77–80 G |
| deferred, with the scope memo | 3.9–4.0 s | 13.7–14.3 s | 70–74 G |

*Same machine, warm, `lean` run on the module with its dependencies built. The output is byte-identical.*

## Builtin attribute tables at startup

Builtin elaborators, macros, parenthesizers and formatters are registered at startup with `KeyedDeclsAttribute.addBuiltin`, which inserts each entry into a table held in a reference created by `builtin_initialize`. That reference is persistent, and the table stored in it is marked multi-threaded, so it is never exclusive.

Every insertion therefore copied the table before adding its entry, and the copy was marked multi-threaded in turn, so registering the hundreds of builtin entries was quadratic. Taking the table out of the reference before updating it does not help, because the table is shared by construction.

slean queues the registrations instead: `addBuiltin` appends the entry to a list kept per reference. The table's only reader, the closure that builds the attribute's initial state, first inserts the queued entries into the table in their original order. The first insertion copies the table and the rest update the copy in place. The table it reads is the one the insertions would have built one by one.

On an empty file, start-up fell from 378.6 M to 367.7 M instructions (−2.9%), and `import Lean` without images from 1,010.4 M to 1,001.3 M (−0.9%). Upstream Lean's change for the same problem, lean4#17072, replaces the field with a list; slean keeps Lean v4.36.0's types.

## Rules for repeated lookups

- **Defer work that only sets a flag** until a case that reads the flag occurs, and then do it in the original order.
- **Memoize by the inputs the answer reads**, held by identity, and bypass the memo whenever user code could read something else.
- **Batch insertions into shared tables.** A table that is never exclusive turns every insertion into a copy; insert queued entries once, at the first read.

## Sources

- Lean 4 v4.36.0: [src/Lean/ResolveName.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/ResolveName.lean) (`resolveGlobalName`, `resolveLocalName`, `resolvePrivateName`, `isReservedName`), [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean) (asynchronously added constants) and [src/Lean/KeyedDeclsAttribute.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/KeyedDeclsAttribute.lean) (`addBuiltin`).
- slean: [crates/slean-env/src/resolve_name.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/resolve_name.rs) (reserved-name predicates, deferred resolutions, the scope memo), [crates/slean-data/src/data/name_trie.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/name_trie.rs) (user names read in place) and [crates/slean-env/src/keyed_decls_attribute.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/keyed_decls_attribute.rs) (queued registrations).
- Measurements, as reported in commits [c41750511](https://github.com/vjeux/slean/commit/c41750511) (private names), [0db70982a](https://github.com/vjeux/slean/commit/0db70982a) (reserved-name predicates), [be21b28df](https://github.com/vjeux/slean/commit/be21b28df) (deferred resolutions and the scope memo) and [923ef6132](https://github.com/vjeux/slean/commit/923ef6132) (builtin attribute registrations).
