# Content-addressed distribution and a proof-term cache

*Chapter 8, deep dive 4. Status: both opt-in. `SLEAN_CDN=1` fetches prebuilt stores from slean's CDN, and a mirror's URL in its place fetches from the mirror; `SLEAN_PROOF_CACHE=<dir>` turns on the proof-term cache. slean's specifications plan both as defaults: the CDN for builds, the proof cache for batch elaboration outside the editor.*

## Downloads and proof terms

Most of what a build does has been done before, on another machine or in an earlier run. Two kinds of reuse follow. A build can download the results of compiling its dependencies instead of compiling them, and an elaborator can reuse a proof term it found before instead of running the tactics again.

The two differ in what they trust. Downloaded module files are data that the reader will use; a cached proof term is a claim that the kernel can check. This deep dive covers slean's design for each: content addressing for the first, a kernel check for the second.

## Objects named by their digest

slean's CDN publishes value stores as *objects*. An object is one `.slean` file holding a closure of modules, named `<digest>.slean`, where the digest is the full 32-byte BLAKE3 hash of the whole file, in lowercase hex. A fetcher checks a downloaded object against its expected size and digest, and deletes it when either differs.

The digest names the asset, not its contents' identity: the store id of the previous deep dive covers only the value store, and two files with the same store but different surrounding sections, such as an interface tier built by another format version, must not share a name. Like any hash, the digest identifies bytes only relative to an index the fetcher trusts; it does not say who built them.

Objects are grouped in *channels*. A channel is one Lean build and one format, and its tag joins the Lean version, the database format version and the value store's layout. The channel's index also records the full Lean githash, and a fetcher uses a channel only when that githash is the running toolchain's, because every module file an object re-creates carries it and Lean refuses parts of another build.

> **Figure 8.10 — A verified fetch** *(static)*
>
> - **Concept:** an index maps a workspace's pinned packages to an object; the object is checked against its size and digest before any byte of it is used, then installed in one of two modes.
> - **Content:** left to right: the channel's release, holding `index.json`, objects `<digest>.slean` and Lake files `<digest>.lake.tar.zst`; the fetch, through `curl` over HTTPS, into the user's cache; a check box "size and BLAKE3-256 digest"; then two branches into a package's build directory: "hydrate mode: decode, re-compact, write the regions beside the traces" and "store mode: place the object as `.store.slean`, decode nothing". In both branches, "unpack Lake files, never overwriting". Finally `lake build`, which checks the traces against the sources and builds only what differs.
> - **Caption:** The object and its Lake files are used only after their sizes and digests match the index entry, which the fetcher reads first to find them.
> - **By hand:** with format version 6 and layout 3, Lean v4.36.0's channel tag is `v4.36.0-f6.3`. A digest has 64 hex digits, 64 × 4 = 256 bits; a store id or a module id has 32, 128 bits.

## The index and the workspace

Each channel has one index, `index.json`, that maps projects at revisions to objects. An entry gives the object's digest and size, its store id, the modules it holds, the digest and size of its Lake files, and the Lake packages it holds, each at the git commit it was built from.

A workspace can use an object when its `lake-manifest.json` pins every one of the object's packages at the same commit. Among those objects, the fetcher takes the one holding the most packages, and the smallest of those. Project names such as `mathlib@v4.36.0` are for display only: a tag can move, and a commit cannot. A fetcher refuses an index whose schema version is newer than its own, or whose format version or layout it does not know, and ignores fields it does not know.

Objects and indexes are the assets of one GitHub release per channel. An object, once uploaded, is never replaced or deleted; publishing adds objects and replaces only `index.json`. The publisher builds objects with the release toolchain on slean's own machines and needs no service besides GitHub.

## Fetch rules

Downloads go through the system's `curl`, so slean carries no TLS implementation of its own. The fetch follows four rules:

1. **Encrypted or local only.** URLs must be `https://` or `file://`; plain `http://` is accepted only for the loopback interface, as a benchmark's local mirror uses, and redirects must stay on `https://` or `file://`.
2. **Checked before use.** An object is verified against its index entry before anything reads it, a verified object is reused without downloading it again, and an interrupted download resumes where it stopped.
3. **Offline when possible.** A build whose imports are already built or cached never touches the network.
4. **Quiet when absent.** When the index or an object cannot be fetched or fails its check, slean falls back to what Lake would do, building or downloading `.olean` files, and notes the miss only in the log `SLEAN_CDN_LOG` names. Standard output and standard error stay those of stock Lean.

The fetch itself treats an object as data: it downloads, checks and places files, and loads no library from them. Later build steps use the installed files as they use files a local build wrote.

## Two install modes

A fetched object is installed in one of two modes:

- **Hydrate mode**, the default: each module whose trace the Lake files hold gets its regions decoded from the object, re-compacted by slean and written beside the trace in its package's `lib/lean`, as `.olean` files that any build can read.
- **Store mode**, used when Lake builds natively (`SLEAN_NATIVE_SLEAN=1`, unless `SLEAN_OLEAN=1` asks for `.olean` files): the object itself becomes the package's `lib/lean/.store.slean`, nothing is decoded at install, and `lean` later reads the modules from it through the region cache of the third deep dive.

> **Core invariant:** a downloaded object is used only after its size and BLAKE3-256 digest match the index entry that named it, and its modules become region files only through slean's decoder and compactor, at install in hydrate mode or at first import in store mode.

## Lake's files

A value store holds a module's regions, not Lake's build state. Each object therefore comes with a second asset, `<digest>.lake.tar.zst`, which holds every other file Lake wrote for each module when the publisher built the project: the `.trace`, `.hash` and `.ilean` files, and the `.c` files with their hashes and setup files. Without them, Lake would rebuild the modules.

In both modes the fetcher unpacks the Lake files where Lake wrote them, never overwriting a file that is already there, so a local build wins. In hydrate mode, stock Lake then finds what `lake exe cache get` would have left, and checks the traces against the user's sources, so a checkout at another revision rebuilds what differs. In store mode, slean's native Lake reads the same files beside the store.

Marking stored modules as built inside slean's own Lake, without Lake's files, would be simpler. But ordinary Lake must recognize the existing build as up to date and print what it prints for one, so the CDN supplies the files Lake checks.

## Measurements

An object can be a delta over another object of the same channel, usually Lean's core, which every project needs. The fetcher applies a delta only over a base whose store id the entry names, and refuses another base.

| Measurement | Value |
|---|---|
| `Init`'s module files: `tar` with `zstd -19 --long`, against a value store | 96 MB against 28 MB |
| Mathlib as a delta value store over Lean's core, plus its Lake files | 274.5 MB + 62 MB = 337 MB |
| Mathlib through `lake exe cache get` | 468 MB in 9,118 files |
| A fresh project requiring Mathlib, filled from a delta object | 137,044 files in 70 s, 10.1 GB peak |
| `lake build` in that project afterwards | 292 jobs, 7.5 s, building only the project |

*Historical measurements from slean's CDN specification and change records, on the samples named; filling the project from a whole closure instead of a delta peaked at 16–20 GB.*

A first download of Mathlib is smaller than Mathlib's own cache, but not dramatically. The store's larger gains are elsewhere: a new revision of a project can ship as a delta that pays only for changed modules, and every project, not only Mathlib, gets one verified artifact.

## The proof-term cache

The second kind of reuse concerns proofs. Elaborating a theorem's proof can take seconds of tactic search, and the result is a term that the kernel checks in a fraction of that time. A cache that maps a proof script to the term it produced saves the search, provided a stale or damaged entry cannot produce an accepted false proof.

slean consults its proof-term cache only when a cache directory is set, elaboration runs asynchronously, the process is not the language server and is not recording its reads, and the theorem's type closes without free variables or metavariables. It keys each theorem's body by three things, hashed together with BLAKE3:

1. the theorem's type, instantiated and closed over the telescope it is elaborated under: the section variables, then its binders;
2. the syntax of its proof, with positions left out, so that moving a proof within a file still hits;
3. the elaboration scope: the options, the namespace and the open declarations.

An entry is a file named by the key's hex digits, under a two-digit directory. It holds the proof term abstracted over that telescope, a BLAKE3 checksum of its encoding, and what the elaboration added that a hit must replay: the reserved names it realized, such as equation lemmas, in order; its auxiliary theorems; and the module uses it recorded.

A body is stored only if its elaboration was clean. It must leave no metavariable or `sorry`, lift no `let rec`, add no auxiliary declaration other than theorems, and log no message inside the body; the entry is written once the command's linters have run.

## Using a cached term

On a hit, in its normal prechecked mode, slean takes these steps before it uses the cached term:

1. read the entry and check its checksum, treating a damaged entry as a miss;
2. check the stored body's shape, and realize again, in order, the reserved names its elaboration realized, such as equation lemmas;
3. instantiate the term over the theorem's telescope, treating a proof that names a constant deprecated since it was stored as a miss, so that elaborating it shows the warning;
4. check the term against the theorem's type on a scratch kernel environment, the elaboration environment's base plus what the proof needs;
5. add, through `addDecl`, the stored auxiliary theorems the environment does not have yet, which the kernel checks;
6. replay the recorded module uses;
7. check that every constant the term names is present, then record the hit at the body's source range.

The scratch check is not the final one: on that environment, other theorems of the file can stand as assumptions. The term is used only after these steps, and the declaration is then added like any other, with the kernel's normal check in its real environment. A failure at any step elaborates the body as if the cache were off, after the cost of the steps already taken. slean also has a measurement mode without the scratch check, which leaves the declaration's own check as the only one.

> **Figure 8.11 — A proof-cache lookup** *(interactive)*
>
> - **Concept:** a cached term is used only after it passes a cascade of checks; a failure falls back to normal elaboration.
> - **Initial state:** a theorem, its key computed from type, syntax and scope, and the seven steps drawn as a cascade, all passing, then "term used" and "declaration added and checked by the kernel".
> - **Control:** one toggle, "the cached term no longer checks". On, step 4 fails, and the cascade turns to "elaborate the proof", which also ends at "declaration added and checked by the kernel".
> - **Caption:** A hit replaces tactic search with checks; a rejected hit pays for those checks and then elaborates normally.
> - **By hand:** the key hashes 3 inputs. In the measurement recorded in slean's format specification, 31 theorems all served from the cache took 7.6 s of wall time and 9.8 s of CPU against 30.8 s and 71.6 s without it: 30.8 / 7.6 ≈ 4.1 times less wall time, 71.6 / 9.8 ≈ 7.3 times less CPU.

> **Core invariant:** a cached term becomes part of a declaration only through the kernel's normal check of that declaration. The cache can save elaboration time; acceptance still rests on the kernel, the environment and its axioms, as for any proof.

## Replay against re-verification

Lake's artifact cache and slean's import images replay bytes: they trust that what comes back is what was stored, and they protect that trust with hashes, seals and identities. The proof cache re-verifies: the kernel checks the cached term against the current statement before the declaration is accepted, so a wrong entry costs time rather than acceptance. That difference is why its key can be generous and its entries plain files.

What the cache does not reproduce are the elaboration's side products. A hit records only the body's top information node, not the info trees that tactics build, so `.ilean` references inside a cached proof and the editor's goal display are absent. That is one reason the cache stays off in the language server.

## Limits

- **Both caches are opt-in.** Without `SLEAN_CDN` and `SLEAN_PROOF_CACHE`, slean fetches no stores and caches no proofs; Lake's own dependency handling is unchanged.
- **A first download is at rough parity.** Mathlib's first download is 337 MB against 468 MB for its own cache, so the CDN wins most on revisions and on packages with no cache of their own.
- **A hit can differ from a fresh elaboration.** If the environment changed under an unchanged statement and script, elaborating again might find another proof; the kernel only guarantees that the cached one still proves the statement.
- **Cached proofs lose their info trees.** Editor features that read them see nothing inside a cached body.

## Sources

- slean:
  - [crates/slean-cdn/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-cdn/src/lib.rs): channels, the index and its schema check, digests, the choice of an object for a workspace, and the verified fetch.
  - [crates/slean-cdn/src/install.rs](https://github.com/vjeux/slean/blob/main/crates/slean-cdn/src/install.rs): `SLEAN_CDN`, packages pinned by commit, the two install modes and the Lake files.
  - [crates/slean-elab/src/proof_cache.rs](https://github.com/vjeux/slean/blob/main/crates/slean-elab/src/proof_cache.rs): when the cache is consulted, keys, entries, the steps before a cached term is used, and the fallback.
  - [specs/037-slean-cdn/spec.md](https://github.com/vjeux/slean/blob/main/specs/037-slean-cdn/spec.md): content-addressed objects, channels, immutable hosting, the fetch rules, Lake's files and the Mathlib measurements.
  - [specs/038-slean-native-format/spec.md](https://github.com/vjeux/slean/blob/main/specs/038-slean-native-format/spec.md): the store install mode, the proof-term cache, its planned default and the 31-theorem measurement.
  - Change record: [113b43d17](https://github.com/vjeux/slean/commit/113b43d17) (Mathlib's delta store and its first download against `lake exe cache get`).
- Lean 4 v4.36.0:
  - [src/lake/Lake/Config/Cache.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Config/Cache.lean): Lake's artifact cache.
  - [src/Lean/AddDecl.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/AddDecl.lean): `addDecl`, through which every declaration reaches the kernel.
- Projects:
  - [BLAKE3-team/BLAKE3](https://github.com/BLAKE3-team/BLAKE3): asset digests, store ids and cache keys.
