# Knowledge database (slean-db)

Status: **O3 design, v0 in progress** (olean/db track). Agreed with the build track (INCREMENTAL.md §6, §8, §11); the term-store mapping is being agreed with the kernel track.

`import Mathlib` takes 3.5 s and 6.9 GB in Lean v4.36.0, and importing was 42% of a 38,409-file build: every process maps ~55k .olean parts and rebuilds the constant table and the extension indexes from scratch. slean-db replaces that with one memory-mapped file per dependency closure, built once per library version, opened in milliseconds, read lazily.

## Facts it is built on (Lean v4.36.0, Mathlib v4.36.0)

Measured with `slean-olean` (all numbers on a 40-core devserver):
- The Mathlib closure is 11,125 modules, 808,087 constants (554,342 theorems), 6.2 GB of `.olean*` data.
- Hash-consed across the closure: the interface tier (types, and values of non-theorems) is 32.9M distinct expressions and 3.4M names; theorem proofs alone are 91.9M expressions; everything together 110.8M expressions and 5.0M names.
- 668,070 constants are exported (`.olean` part); 203,735 of them are the same objects as in the private part, the rest are weakened (theorems become axioms when exported).
- Decoding every module into one shared slean-term store takes 6.1 s; the reader and writer round-trip every file byte for byte, so the database can always regenerate Lean-identical `.olean` data.

## Semantics: exactly Lean's environments

A file's environment is determined by its own import list, and slean-db reproduces it exactly (coordinator decision, Dec 7):
- **Module order**: depth-first post-order from the file's imports (`importModulesCore`). Every module index, every tie among imported extension entries and every duplicate-constant resolution follows it.
- **Duplicate constants**: in module order, a later copy replaces an earlier one if it subsumes it (`subsumesInfo`), otherwise the import fails (1,022 duplicates in the Mathlib closure, all subsumed).
- **Module system levels**: `import` gives the exported data, `import all` the private data, the language server the server data; `meta` imports carry IR.
- **Extension entries**: per module, per extension, in module order; scoped entries stay keyed by namespace until `open`.

The database stores the data of every module once and resolves an environment at query time: given an import list it computes the module order (a graph walk over 11k modules, sub-millisecond), and every lookup filters by membership and sorts by that order. Nothing is precomputed per import list, so one database serves every file of the closure.

## Tiers

| Tier | Contents | Representation | Loaded |
|---|---|---|---|
| Modules | names, import lists with flags, source fingerprints, per-module ranges | fixed-size records | at open (a few hundred KB) |
| Interface terms | names, levels, expressions of all types and exposed definitions, hash-consed across the closure, 128-bit fingerprint per constant | a frozen slean-term store, mapped (zero copy): a database term id is a slean-term id | pages on first touch |
| Constants | name, kind, universe parameters, type, value reference, kind-specific data; exported and private versions | fixed-size records + side tables | pages on first touch |
| Proofs | theorem values (and other non-exposed values) | per-declaration blobs of nodes referencing interface ids, compressed | on demand, into a slean-term `Local` overlay |
| Name index | name -> constant records (several for duplicates) | open-addressing hash table on Lean's `Name.hash` | pages on first touch |
| Extension entries | every module's entries for every extension, as Lean objects | compacted object regions (the `.olean` object layout, rebased into the database) | on demand |
| Indexes | instances, simp lemmas, unification hints, `ext` lemmas, notations and parser tokens, reducibility, ... | global discrimination tries whose values carry (module, entry index); a query filters and orders by the environment | on demand |
| Code | IR declarations (`.ir`), later native code | as in `.ir` | on demand |

Index values carry their module and position, so a lookup returns exactly what Lean's `DiscrTree` built by `addImportedFn` for that environment would return, in the same order: insertion order is module order then entry order, and `insertVal` keeps the first position of equal values (`==` on the value) with the last value.

## Fingerprints (for the build track)

128-bit, computed at build time (INCREMENTAL.md §6): per constant an `interface` hash (name, kind, universe parameters, type, and for exposed definitions the value and hints) and a `body` hash; per extension entry a structural hash of its object graph (tag, scalars, child hashes; one linear pass, since children precede parents in a compacted region); per index node a Merkle hash of its ordered values and children. Binder names, binder infos and mdata are included: they change elaboration.

## Build store primitives (for the build track)

slean-db also provides the storage of the build track's store (INCREMENTAL.md §8): a mapped append-only blob file and an action-cache file (an open-addressing index on 128-bit keys whose values are short entry lists), one writer and many readers under a file lock, crash-safe appends. The build track owns their schema.

## Commands

- `slean db build --out <file> --roots <modules> <search path>`: build a database from `.olean` files.
- `slean db stats <file>`, `slean db find <file> <name>`: inspect.
- `slean check --olean <project>` (O2) re-verifies every declaration with slean-kernel, reading constants from `.olean` files or from a database.

## Milestones

- **O3 v0**: modules, constants, interface terms and proofs, name index; opens in under 100 ms; lookups by name with environment resolution; verified against the olean reader on every constant of the closure.
- **O3 v1**: instance and simp-lemma indexes with Lean-identical results; extension entries as mapped Lean objects; fingerprints.
- **O3 v2**: the frontend's import path (with the frontend and runtime tracks); build-store primitives.
