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
| Proofs | theorem values (and other non-exposed values) | per-declaration blobs of nodes referencing interface ids, optionally in zstd blocks; in the database file, in a companion `.proofs` file, or left out (below) | on demand, into a slean-term `Local` overlay |
| Name index | name -> constant records (several for duplicates) | open-addressing hash table on Lean's `Name.hash` | pages on first touch |
| Extension entries | every module's entries for every extension, as Lean objects | compacted object regions (the `.olean` object layout, rebased into the database) | on demand |
| Indexes | instances, simp lemmas, unification hints, `ext` lemmas, notations and parser tokens, reducibility, ... | global discrimination tries whose values carry (module, entry index); a query filters and orders by the environment | on demand |
| Code | IR declarations (`.ir`), later native code | as in `.ir` | on demand |

Index values carry their module and position, so a lookup returns exactly what Lean's `DiscrTree` built by `addImportedFn` for that environment would return, in the same order: insertion order is module order then entry order, and `insertVal` keeps the first position of equal values (`==` on the value) with the last value.

## Fingerprints (for the build track)

128-bit, computed at build time (INCREMENTAL.md §6): per constant an `interface` hash (name, kind, universe parameters, type, and for exposed definitions the value and hints) and a `body` hash; per extension entry a structural hash of its object graph (tag, scalars, child hashes; one linear pass, since children precede parents in a compacted region); per index node a Merkle hash of its ordered values and children. Binder names, binder infos and mdata are included: they change elaboration.

Serialization, version 1 (`fp::FP_VERSION`; `crates/slean-db/src/fp.rs`). A fingerprint is the first 16 bytes of BLAKE3, read little-endian, over bytes made of a domain tag, a kind byte, then fields: integers as `u64` little-endian, child fingerprints as 16 bytes, strings and byte strings length-prefixed (`u64`), natural numbers as their count of 64-bit limbs then the limbs (no leading zero limbs).

| Tag | Kinds and fields |
|---|---|
| `N` name | 0 anonymous; 1 `str`: prefix, string; 2 `num`: prefix, number |
| `L` level | 0 zero; 1 succ: l; 2 max: a, b; 3 imax: a, b; 4 param: name; 5 mvar: name |
| `E` expression | 0 bvar: index; 1 fvar: id; 2 mvar: name; 3 sort: level; 4 const: name, count, levels; 5 app: f, a; 6 lam and 7 forall: binder name, binder info byte, type, body; 8 let: name, nonDep byte, type, value, body; 9 nat literal: limbs; 10 string literal: bytes; 11 mdata: map, expression; 12 proj: structure name, index, expression |
| `M` metadata map | count, then per entry the key name and a value: 0 string, 1 bool, 2 name, 3 nat, 4 int (sign byte, magnitude), 5 syntax |
| `S` syntax | 0 missing; 1 node: info, kind, count, children; 2 atom: info, string; 3 ident: info, raw substring, name, preresolved names |
| `C` constant interface | kind (0 axiom … 7 recursor), name, universe parameters, type, then the kind's fields in `ConstantInfo` order, lists as count then names; a definition or opaque constant includes its value |
| `B` constant body | the value of a definition, opaque constant or theorem |
| `K` index key | 0 star; 1 other; 2 literal: 0 nat (limbs) or 1 string (bytes); 3 fvar: name, arity; 4 const: name, arity; 5 arrow; 6 proj: structure name, index, arity |
| `T` index node | key, count, value fingerprints (the entries' `O` fingerprints, in the environment's order), count, children's `T` fingerprints in array order |
| `R` index | count, the roots' `T` fingerprints in fold order |

The database stores the fingerprint of every name, level and expression of its term store (by id), of every extension entry of every module (`O` objects: 0 boxed scalar, 1 constructor: tag, count, children, scalar bytes as stored; 2 array; 3 scalar array: element size, bytes; 4 string; 5 bignum: sign, limbs; 6 thunk, task or ref: tag, value), with each module's entries of an extension hashed together in order (`X`: extension name, count, entry fingerprints), and the interface and body fingerprints of every constant record (each version: a `module` file's exported and private versions can differ, e.g. a theorem exported as an axiom). A theorem's proof is never part of an interface.

## Build store primitives (for the build track)

slean-db also provides the storage of the build track's store (INCREMENTAL.md §8): a mapped append-only blob file and an action-cache file (an open-addressing index on 128-bit keys whose values are short entry lists), one writer and many readers under a file lock, crash-safe appends. The build track owns their schema.

## Importing from the database (O3 v2, spec 018 FR9)

With `SLEAN_DB=<database>`, `importModules` reads the modules the database holds through its import tables (`PARTS`, `PART_PATHS`, `PART_HASHES`: per part file its path, its identity when the database was built, size, base address and root object, and the hashes of its constants' names). A module is served when the `.olean` Lean resolves for it (`findOLean`, unchanged) is still the file the database was built from (one `stat`); its parts are then mapped at their base addresses with the recorded roots, from their region archives (`.slean-regions`) when those hold the same versions, else from the files, and the import reads none of their bytes to do it; `finalizeImport`'s constant maps take the names' hashes from the database instead of the names. A module the database lacks or whose file changed is read from its files, so a database only ever changes how the same objects are found. `SLEAN_DB_STATS=<file>` appends `served <n> declined <n>` (the module reads so far) at the end of each import.

Build it from the directories the importing processes search, in their order (Lake's `LEAN_PATH`, then the toolchain's `lib/lean`): `slean-db build --out=mathlib.sleandb --roots=Mathlib <dirs>...`.

`import Mathlib`, archives present, import images off, same machine (Dec 11 2026, warm, three runs each): `importModulesCore` 0.45–0.53 s → 0.33–0.37 s (78,026 → 11,279 `stat`s; region pages resident after it 2.30 → 1.46 GB); the whole import 2.97–3.11 s → 2.84–3.11 s, peak RSS 4.67 → 4.84 GB (the tables' pages).

## Proof tier layouts (spec 018 FR8, DEC-3)

Downstream elaboration never reads a theorem's proof, so the proof tier can live apart from the interface: in the database file (`inline`), in a companion file next to it (`<db>.proofs`, attached with `Db::attach_proofs`), or nowhere (`omit`: an interface-only database, whose proof requests fail with `Error::NoProofs`). Either way the blobs can be compressed in zstd blocks of about 256 KiB (pure Rust, `ruzstd`'s fastest level), decompressed on demand into a cache bounded by `SLEAN_DB_PROOF_CACHE_MB` (256 MB by default). A companion file records the interface it belongs to (`ProofMetaRec::interface_id`, BLAKE3 of the module and constant tables) and the fingerprint of its own sections, and attaches only to that database. `slean-db relayout` converts a database between layouts without rebuilding, copying every other section byte for byte.

Inside a blob, a reference to one of its own records is its distance back from the record holding it (1 for the record just before), so the children a record follows take one byte: Mathlib's proof blobs went from 577.7 MB (absolute record indices) to 492.2 MB, and compress 1.83x instead of 1.32x.

Mathlib v4.36.0 (11,125 modules, 554,342 proofs; measured Dec 11 2026, same machine):

| Layout | Database file | Proofs file | Total |
|---|--:|--:|--:|
| inline, plain | 3,401 MB | | 3,401 MB |
| inline, zstd | 3,176 MB | | 3,176 MB |
| companion, plain | 2,905 MB | 497 MB | 3,401 MB |
| companion, zstd | 2,905 MB | 271 MB | 3,176 MB |
| interface only | 2,905 MB | | 2,905 MB |

The interface file is the term store (1,900 MB), the fingerprint tables (772 MB, for the build track) and the records and indexes (232 MB). Decoding every proof (30 threads): 0.33 s plain, 0.77 s from zstd blocks with the default cache (1,889 block decompressions), 0.85 s with a 16 MB cache.

## Commands

- `slean db build --out <file> --roots <modules> <search path>`: build a database from `.olean` files (development tool `slean-db build --out=<file> --roots=A,B [--layout=inline|companion|omit] [--compress[=BYTES]] <search path>`).
- `slean-db relayout <db> --out=<file> [--layout=...] [--compress[=BYTES]]`: the same database with its proofs laid out anew.
- `slean db stats <file>`, `slean db find <file> <name>`: inspect (`slean-db stats <file> --sections`: the size of every section).
- `slean-db proofs <db> [--cache-mb=N] [--release]`: decode every proof, reporting time, the block cache and peak memory.
- `slean check --olean <project>` (O2) re-verifies every declaration with slean-kernel, reading constants from `.olean` files or from a database.

## Milestones

- **O3 v0**: modules, constants, interface terms and proofs, name index; opens in under 100 ms; lookups by name with environment resolution; verified against the olean reader on every constant of the closure.
- **O3 v1**: instance and simp-lemma indexes with Lean-identical results; extension entries as mapped Lean objects; fingerprints.
- **O3 v2**: the frontend's import path (with the frontend and runtime tracks); build-store primitives.
