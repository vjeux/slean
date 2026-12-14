# `.slean` files and the region cache

*Chapter 8, deep dive 3. Status: reading is on: `lean` reads a module from its directory's store, or from the module's own `.slean` file when the directory has no `.olean` file for it. Writing modules as `.slean` files is opt-in: `lean -o M.slean`, or `SLEAN_NATIVE_SLEAN=1` for a Lake build. `SLEAN_OLEAN=1` reads and writes `.olean` files only.*

## Reading modules from `.slean` files

The value store of the previous deep dive is compact and checkable. Used only as an archive, it would be decoded back into `.olean` files beside every project that uses it. slean's format specification instead makes the store something `lean` reads directly: a module held in a `.slean` file is imported from it, and no `.olean` file is written beside the project. The decoded regions still take disk space, in one per-user cache that every project of the user shares.

The difficulty is the decoding cost. Decoding `import Mathlib` from a pointer-free format costs about 300 CPU-seconds and 5 GB of private memory per process, slean's format specification estimates, and a parallel build runs dozens of processes. The answer is a per-user cache of regions, filled when a module is first needed and mapped by later processes.

## The container

A `.slean` file uses the database container of slean's storage layer:

| Bytes | Contents |
|---|---|
| 0–7 | the magic `SLEANDB1` |
| 8–11 | the format version, 6 |
| 12–15 | flags: bit 0 marks a packed file |
| 16–55 | the Lean version, padded with zeros |
| 56–95 | the Lean githash |
| 96–99 | the number of sections |
| 100– | 24 bytes per section: its id, its codec, its offset and its length |

In the full form, the header fills 4,096 bytes and every section starts on a 4,096-byte boundary, so a raw section can be read in place from a mapping. Each section names its *codec*: 0 for raw bytes, 1 for one zstd frame, 3 for brotli in independent chunks of at most 8 MiB, and 2 or 4 for the compact form of a term store. Sections under any codec but 0 are decoded once, when the file is opened.

A module's own `.slean` file uses the packed form: the header ends after the section table, and the sections follow without alignment, all raw. That makes a small module's file about seven times smaller than one with every section on its own page, and it is read whole, never mapped as a database.

> **Figure 8.8 — A full and a packed `.slean` file** *(static)*
>
> - **Concept:** the same sections can be laid out for mapping, page by page, or packed for small files.
> - **Content:** two horizontal bars. The full file: a 4,096-byte header with its section table, then four sections, each starting on a page boundary with padding drawn hatched. The packed file: a 100-byte header, a 96-byte table, then the same four sections back to back.
> - **Caption:** A store meant to be mapped aligns its sections to pages; a module's own file packs them.
> - **By hand:** 4 sections take 4 × 24 = 96 bytes of table. The packed header and table take 100 + 96 = 196 bytes, against 4,096 for the full header. In the full form, each section after the first starts at the next multiple of 4,096 bytes, while the table records every section's actual length.

The version and the githash identify the build a store belongs to. Every file a store re-creates carries that githash in its header, and a Lean build that checks githashes, as Lean's release builds do, refuses a file whose githash differs from its own.

## Where `lean` looks for a module

`lean` resolves each import to a directory of its search path, as Lean's `findOLean` does, then looks in that directory in a fixed order:

1. the directory's store, `.store.slean`, if it holds the module: a toolchain's Lean core or a package's downloaded store;
2. the module's own `M.slean`, if `M.olean` does not exist;
3. the module's `.olean` files, as before.

A delta store's base is found among the stores of the search path by its store id. With `SLEAN_OLEAN=1`, the first two steps are skipped, so that slean reads `.olean` files as stock Lean does.

```rust
// slean (Rust): crates/slean-db/src/native.rs, find
pub fn find(dir: &Path, name: &str, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Held> {
    if let Some(h) = find_in_store(dir, name, search) {
        return Some(h);
    }
    let mut olean = dir.to_path_buf();
    olean.extend(name.split('.'));
    let olean = olean.with_extension("olean");
    if olean.exists() {
        return None;
    }
    find_own(&olean)
}
```

The order puts an existing `.olean` file ahead of a module's own `.slean`, so a project that already has `.olean` files keeps reading them. A directory's store comes first because it is how a toolchain or a downloaded package ships its modules in place of `.olean` files.

## The region cache

A module found in a `.slean` file is mapped from the *region cache*: a directory under the user's cache, `~/.cache/slean/regions` by default, with one entry per module, named by the module's id. The first process of the user that needs a module decodes it and writes its regions there; later processes map them while the entry stays in the cache.

Writing an entry takes four steps:

1. decode the module from its store, as far as the module needs;
2. re-compact its parts with slean's compactor, which gives the bytes its `.olean` files would have;
3. write each part under a temporary name, rename it into place, and record it as validated;
4. write the entry's `.complete` marker last.

Two processes that fill the same entry at once write the same bytes, so either order is right. When a module comes from a store, the modules decoded along with it are written too, in parallel, since the next imports usually ask for them. An entry that was evicted, or never completed, is simply filled again.

> **Figure 8.9 — A cold and a warm import from a store** *(interactive)*
>
> - **Concept:** a process that finds no cache entries decodes the store and writes them; a process that finds them maps them.
> - **Initial state:** a `.store.slean` file on the left, the region cache in the middle, and one process on the right that decodes the store, writes cache entries and then maps them. A timing label reads 7.92 s and 6.5 GB.
> - **Control:** one toggle, "cache warm". On, the decode arrow disappears, the process maps the existing entries, and the label reads 0.70 s and 1.4 GB.
> - **Caption:** A cold import of `Lean` pays for decoding; a warm one costs about what mapping `.olean` files costs.
> - **By hand:** 7.92 / 0.70 ≈ 11.3 times faster warm than cold; warm, 0.70 s against 0.78 s for the same toolchain built with `.olean` files.

The numbers are for one process running `import Lean` on a toolchain whose `lib/lean` holds Lean's core as one 109 MB store and no `.olean` file. The cold run writes 2,554 module entries, 2.0 GB of regions; it takes 36.5 s without its read-ahead and parallel writes. A process with no writable cache decodes each module in memory instead and loads its regions from the decoded bytes, with the same validation: one such run took 41 s for the same import, module by module.

## Conditions for mapping cached regions

The region cache holds raw-pointer files, the kind of file the first deep dive walks before using. slean maps a cache entry without a walk under three conditions, a policy about how entries are made and checked:

1. **slean wrote the entry.** Its regions come from slean's compactor, run over objects the decoder produced with its checks: every reference in range, every recomputed field evaluated.
2. **The record holds the file's identity.** slean registers each file in the record when it puts the file in place, its identity sealed under the user's key: a structural result learned from construction, not from a walk. The walk is skipped only for that exact file version.
3. **The file has not changed since.** A write to a cache entry changes its identity, so a modified file, or one another process placed there, is walked like any other region file.

Downloaded bytes never become regions directly. A store from elsewhere is decoded and re-compacted, so the raw pointers a process maps were either written by its own user's slean or walked by the validator.

> **Core invariant:** slean maps a cached region without a walk only when the record holds that exact file identity, which slean adds when it writes the entry itself; any other file in the cache is walked first.

## Writing `.slean` files

`lean -o M.slean` writes the module as a one-module store under the local profile, every section raw for speed. Its files, re-created, are byte for byte what `lean -o M.olean` writes, so the format changes nothing a later import sees. Lake's native mode, opt-in with `SLEAN_NATIVE_SLEAN=1`, builds every module as its own `.slean` file, writes Lake's traces as it does for `.olean` files, and keeps the module's id beside them.

Other tools follow the same rule. `leanchecker` replays a module from its own `.slean` or from a directory's store, and the Rust readers of module files find modules held natively, mapped from the same region cache. REPL pickles can be written as one-module `.slean` files too, under a temporary name and renamed into place.

## Limits

- **A cold import is slow.** A cold `import Lean` takes 7.92 s and 6.5 GB in one process while the user's cache fills.
- **The cache costs disk space.** Lean's core takes 2.0 GB of regions per user and toolchain, and an evicted entry is written again when needed.
- **Imports still load proofs.** Leaving theorem bodies unloaded until something needs them is specified in slean's format specification but not built.
- **Native output is opt-in.** Lake builds `.olean` files unless asked otherwise, and stock Lean cannot read a `.slean` file at all.

## Sources

- slean:
  - [crates/slean-db/src/native.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/native.rs): the lookup order, `SLEAN_OLEAN`, stores per process and the region cache.
  - [crates/slean-env/src/native_slean.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/native_slean.rs): `lean`'s reading of modules from `.slean` files and in-memory decoding.
  - [crates/slean-db/src/format.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/format.rs): the container, its codecs and the packed form.
  - [crates/slean-build/src/lake/slean_files.rs](https://github.com/vjeux/slean/blob/main/crates/slean-build/src/lake/slean_files.rs): Lake's native mode.
  - [specs/038-slean-native-format/spec.md](https://github.com/vjeux/slean/blob/main/specs/038-slean-native-format/spec.md): `.slean` as the native format, the region cache, and the cost of decoding in every process.
  - [specs/018-database/spec.md](https://github.com/vjeux/slean/blob/main/specs/018-database/spec.md): section codecs and packed files.
  - Change record: [01c7fd003](https://github.com/vjeux/slean/commit/01c7fd003) (`lean` reading `.slean` files through the region cache, with the `import Lean` measurements).
- Lean 4 v4.36.0:
  - [src/Lean/Util/Path.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/Path.lean): `findOLean` and the search path.
