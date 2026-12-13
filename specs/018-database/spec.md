**ID**: `018-database` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: olean/db · **Builds on**: spec 001, spec 017

# The knowledge database (slean-db)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean-db replaces Lean's per-process import (mapping every `.olean` part and rebuilding the constant table and the extension indexes) with one memory-mapped, content-addressed file per dependency closure, built once and read lazily (DATABASE.md). It is only a faster way to get the same environment: whatever a file sees through the database, it would have seen through Lean's `importModules`. Its fingerprints are what slean's incremental build keys its reuse on (INCREMENTAL.md §6, §11), so they have to depend on content alone.

## Terms

- **Closure**: the modules a set of roots imports, transitively; one database per closure.
- **Environment**: what a file's import list resolves to: module order, constants, extension entries and indexes.
- **Fingerprint**: a 128-bit hash, serialization version 1 (`fp::FP_VERSION`, the tables of DATABASE.md "Fingerprints").
- **Interface**: a constant's name, kind, universe parameters, type and, for exposed definitions, value and hints; a theorem's proof is never part of it.

## Requirements

- **FR1 — Lean's environments.** For an import list, the database MUST resolve the environment Lean's `importModules` builds: module order is the depth-first post-order of the imports (Init.Prelude first, the roots last), and every constant lookup gives the constant Lean finds.
- **FR2 — Lean's indexes.** An index built from the database (instances, simp sets) MUST hold exactly the entries, in the same order, that Lean's `addImportedFn` builds for the same environment, node for node.
- **FR3 — Content-addressed constant fingerprints.** A constant's interface and body fingerprints MUST be the fingerprints computed from the `.olean` files directly, in an unrelated term store, proofs included in the body.
- **FR4 — Content-addressed extension entry fingerprints.** An extension entry's fingerprint MUST depend on the entry alone: the same module's entries get the same fingerprints in databases of different closures, and distinct entries get distinct ones. A database MUST store the entries' own fingerprints for the extensions its indexes are built from (instances, simp sets: their Merkle trees' values, FR5) and, for every module and extension with entries, the fingerprint of the whole array; it does not store the entries' own for other extensions.
- **FR5 — Content-addressed index fingerprints.** An index's Merkle fingerprints MUST depend on the environment's content alone: the same environment in databases of different closures has the same roots node for node, and a larger environment changes them.
- **FR6 — Store independence.** A name, level or expression MUST get the same fingerprint whatever term store and ids hold it.
- **FR7 — One serialization.** The fingerprint tables a database stores MUST equal what the fingerprinter computes for the same terms. Since format 6 a database stores the name table only (a compact database recomputes it when unpacked); the level and expression tables are computed in memory while building, for the constant and extension entry fingerprints, and not stored.
- **FR8 — Interface and proof tiers.** A database MAY hold its theorem proofs in its own file, in a companion proofs file, or nowhere (interface only), plain or in compressed blocks (DEC-3). Opened without its proofs, it MUST resolve every module, constant, extension entry and index exactly as the database with them does, and a request for a proof MUST return the typed error `Error::NoProofs`, never panic. With its companion file attached it MUST give every proof exactly as the database with inline proofs does, and a companion file of another database, or of another build of the same closure, MUST be refused (`Error::ProofsMismatch`). Reading compressed proofs MUST keep the cache of decompressed blocks within its budget (`SLEAN_DB_PROOF_CACHE_MB`, 256 MB by default), one block aside.
- **FR9 — Importing from the database.** With `SLEAN_DB` naming a database, a module whose `.olean` (the file `findOLean` resolves) is the file the database was built from (the same device, inode, size and times) MUST be imported through the database's import tables: each part mapped at its base address with the recorded root, from its region archive when the archive holds that version of the file, so that the import reads none of its bytes; the objects are those of the files; and the constant maps take each name's hash from the database. A module the database lacks, or whose file changed, MUST be imported from its files as without `SLEAN_DB`, and without `SLEAN_DB` no module is read through a database.
- **FR10 — Section codecs.** Each section of a database file MUST be stored under the codec its header entry names (the entry's second field: 0 raw, 1 one zstd frame). A raw section is read in place from the mapping; a section under another codec MUST be decoded once when the database is opened, into an aligned buffer its records are read from, and the database MUST then answer every query as it does with the section raw. The term store and the proof tier's sections, read in place through their own structures, MUST be raw: a database storing one of them under a codec, or naming an unknown codec, MUST be refused. A relayout keeps each section's codec.
- **FR11 — Compact databases.** A database MAY be stored compact: its term store in the compact form (each object's view in varints, an expression's children as distances from its own id, one zstd frame, codec 2), every other section but the proof tier's as one zstd frame, and nothing that can be recomputed (the term store's hashes, flags, loose bound variable ranges, supports and indexes; the name fingerprints). Unpacking it MUST give the database it stands for: every section the same but the term store, which MUST be the same store (ids and unused slots kept, the same compact form), and the name fingerprint table recomputed. A malformed compact store MUST be refused with an error. Opening a compact file MUST unpack it once and keep the result in the user's cache directory by the file's identity, so that later opens map it as any database.
- **FR12 — The value store.** A closure's module parts MAY be stored as a value store (`slean_db::values`): every object of every part, modules in closure order and each part's objects in address order, hash-consed by content (identical objects anywhere in the closure stored once, except bignums, which Lean's compactor never shares) and encoded without pointers in three columns: per object its body's length and the formula (if any) of a cached field left out of the body because Lean's own formula gives it back from the children (a `Name`'s hash, a `Level`'s or an `Expr`'s data); its body (what its layout does not imply); its children, a boxed scalar as its word and an object as its move-to-front rank (decoded over the same Fenwick tree, with no table of ids). A module table gives each module's name, its parts' header fields and their roots. Decoding MUST rebuild every object exactly (the left-out fields recomputed, each one checked to derive), and re-compacting a module's parts from the decoded store with slean-olean's compactor MUST give the bytes of its files; a malformed store (truncated, a reference out of range, a field that does not derive) MUST be refused with an error.
- **FR13 — Hydrating a database's module files.** A database MAY carry its closure's value store (sections VALUES_MODULES, VALUES_LENS, VALUES_BODIES, VALUES_REFS; `slean-db build --values`; the references column in `refcode`'s coding). VALUES_MODULES holds the object count, the store's content id and segment size, a segment table (where each segment's objects and references start, so that segments decode in parallel), the packages of the search-path entries the modules came from, and the module table (per module its bound, entry and chains); `values::LAYOUT` numbers this layout. From such a database alone every module file of its closure (each module's `.olean` chain and `.ir` chain) MUST be reproducible byte for byte (`slean-db hydrate`). With `SLEAN_DB` naming one, the module search path (`addSearchPathFromEnv`) MUST include, after `LEAN_PATH`'s entries, a directory holding those files, hydrated once per store (named by its content id, stored with the module table and checked against the columns before hydrating, under `SLEAN_HYDRATED_CACHE`, else `$XDG_CACHE_HOME/slean/hydrated`) and put in place whole (written under a temporary name, marked complete, then renamed), so that a module whose files are absent is imported from the database: put last on the search path (after `LEAN_PATH` and the toolchain's entries, so that it serves only modules found nowhere else), with the store's package directories made when the search path is set and each module's files written when it is imported (decoding the store only as far as the module needs: its objects are numbered in closure order, and the module table gives each module's bound); `SLEAN_DB_HYDRATE=0` turns this off, and a database that cannot be hydrated is reported and skipped.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `build_open_and_look_up` | integration |
| FR2 | `instance_tree_is_leans`; `simp_trees_are_leans` | integration |
| FR3 | `database_constant_fingerprints_are_content_hashes` | integration |
| FR4 | `extension_entry_fingerprints_are_content_hashes` | integration |
| FR5 | `index_merkle_fingerprints_are_content_hashes` | integration |
| FR6 | `fingerprints_are_store_independent` | integration |
| FR7 | `table_builder_matches_fingerprinter` | integration |
| FR8 | `interface_and_proof_tiers_resolve_like_one_database`; `compressed_proofs_stay_within_the_cache_budget` | integration |
| FR9 | `database_records_read_like_files`; `without_a_database_nothing_is_recorded` | integration |
| FR10 | `coded_sections_open_to_the_same_database`; `coded_sections_decode_aligned` | unit, integration |
| FR11 | `compact_database_unpacks_to_the_same_database`, `a_database_hydrates_its_module_files` (a value store packed: its references raw, its sections the same unpacked); slean-term `compact_form_unpacks_to_the_same_store_file`, `malformed_compact_stores_are_refused` | unit, integration |
| FR12 | `value_store_unpacks_to_the_module_files`; `malformed_value_stores_are_refused` | integration |
| FR13 | `a_database_hydrates_its_module_files`, `a_hydrated_directory_holds_the_module_files`, `a_module_hydrates_from_a_prefix_of_the_store`, `entries_name_their_packages` | integration |

The tests read the toolchain's `.olean` files (`LEAN_SYSROOT`, or `lean --print-prefix`).

## Decision log

### DEC-1 — One database per closure, environments resolved at query time

A database stores each module's data once and resolves an environment when asked (a graph walk over the closure's modules, then filtering and ordering every lookup by that environment), so one file serves every file of the closure; nothing is precomputed per import list. Rejected: a database per import list (thousands of near-identical files for Mathlib). Dec 7, 2026.

### DEC-2 — Fingerprints are content hashes, not ids

The build track reuses results across processes and across closures, so a fingerprint can only depend on what it hashes: term-store ids and module indexes differ between closures. BLAKE3 over a fixed serialization (version 1), with binder names, binder infos and metadata included because they change elaboration. Dec 7, 2026.

### DEC-3 — Interface and proof tiers may split into separate files

vjeux, Dec 11: "Yes, add the interface-proofs split to perf-db scope" (after asking whether `slean-db` can split lightweight interfaces from cold proof blobs). Downstream elaboration never inspects theorem proof bodies (about 74% of Mathlib's expressions and over 99% of certificate-heavy proofs); splitting `PROOF_OFFSETS` and `PROOFS` into an optional companion `.proofs` file (or omitting them in interface-only builds) lets downstream consumers download and map only the interface tier while keeping full kernel verification available when the proof file is attached. `perf-db` adds FR8 and its verification test with the implementation. Dec 11, 2026.
