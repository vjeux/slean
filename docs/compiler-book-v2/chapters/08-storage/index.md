# Chapter 8 — Module formats and storage

*`.olean` files as memory images, what reading them trusts, and slean's validated, pointer-free and content-addressed formats*

This chapter covers what happens to a module after it is checked and compiled. The input is the module's data: the `ModuleData` of each of its parts (Chapter 3), with its declarations and extension entries, and its compiled code (Chapter 7). The outputs are files on disk, an `.olean` file and its siblings, and, in every later process that imports the module, the same objects back in memory, ready to use.

Lean makes that last step nearly free. An `.olean` file is a memory image: the next process maps it at its preferred address and uses its objects where they lie, without decoding them. Imports are fast as a result, and the reading process trusts each file's contents.

## Compacted regions

`import Mathlib` reads 55,625 region files, 7.86 GB in all, holding about 156 million objects. Decoding that many objects from a portable format in every process would be slow: slean's format specification estimates about 300 CPU-seconds and 5 GB of private memory per process for a pointer-free decode of `import Mathlib`.

Lean avoids decoding. Its *compactor* copies an object graph into one contiguous block, a *compacted region*, and stores every pointer as the address its target will have once the block is mapped at a chosen *base address*. A later process that maps the file at that address, with the regions it points into at their own base addresses, finds every stored pointer already correct.

## `Nat.add` in a compacted region

The smallest useful example is one name. A `Name` is a chain of components whose outermost constructor holds the last one: `Nat.add` is `Name.str (Name.str Name.anonymous "Nat") "add"`. Each `Name.str` also caches the hash of its whole name in a scalar field (Chapter 3). This program writes the name alone to a file with Lean's own compactor:

```lean
-- Lean source
import Lean
open Lean

unsafe def save : IO Unit := do
  let _ ← CompactedRegion.save "NatAdd.olean" `NatAdd `Nat.add #[] none

@[implemented_by save] opaque saveSafe : IO Unit
def main : IO Unit := saveSafe
```

The argument after the file name is the *key*, from which the base address is derived; for a module, the key is the module's name. Run with `lean --run`, Lean v4.36.0 writes a file of 240 bytes. It uses the `.olean` container but holds one `Name`, not a module's `ModuleData`:

| Offset | Bytes | Contents |
|---|---|---|
| 0 | 88 | header: `olean`, version 2, flags 1, the version `4.36.0`, the githash `611c117b…`, the base address `0x55F0F8A50000` |
| 88 | 8 | the root word: the address `0x55F0F8A500D0`, offset 208 |
| 96 | 40 | string `"Nat"`: object header, size 4, capacity 4, length 3, the bytes `Nat` and a terminating 0, then padding |
| 136 | 32 | `Name.str`: object header; the fields `0x1`, which is `Name.anonymous` as an immediate, and the address of offset 96; the hash 11,442,535,297,760,353,691 |
| 168 | 40 | string `"add"`, laid out like `"Nat"` |
| 208 | 32 | `Name.str`: the addresses of offsets 136 and 168; the hash 17,073,733,886,952,259,026 |

> **Figure 8.1 — The name `Nat.add` as a 240-byte region** *(static)*
>
> - **Concept:** a region is objects in their memory layout, each after the objects it points to, with pointers stored as the addresses they will have once the file is mapped.
> - **Content:** a horizontal strip of 240 bytes in six blocks at offsets 0, 88, 96, 136, 168 and 208, drawn to scale. Arrows run from the root word forward to the block at 208, and back from 208 to 136 and 168, and from 136 to 96. Each `Name.str` block shows its reference count 0, its two fields and its hash; each string block shows its size, capacity, length and bytes.
> - **Caption:** Every stored address is where its target will be once the file is mapped at its base address.
> - **By hand:** 88 + 8 + 40 + 32 + 40 + 32 = 240 bytes. A string object takes 8 + 3 × 8 + 4 = 36 bytes, padded to 40; a `Name.str` takes 8 + 2 × 8 + 8 = 32. The root word holds 0x55F0F8A500D0, and 0x55F0F8A500D0 − 0x55F0F8A50000 = 0xD0 = 208.

Four properties of the format show in these bytes:

1. **Objects after their children.** The compactor writes an object after the objects of the same region it points to, so those pointers refer to earlier offsets. In this file the root word, right after the header, is the exception: it points forward to the root object, written last. In general a root word can also hold an immediate or point into a dependency region.
2. **Counts of zero.** Every object has the reference count 0: it is *persistent* ([Chapter 1](../01-objects/index.md#memory-reclamation-tracing-reference-counting-and-regions)), never counted and never freed on its own.
3. **Absolute addresses.** A pointer field holds the base address plus the target's offset. Immediates, such as `Name.anonymous`, are stored as they are.
4. **Maximal sharing.** An object reached twice is written once. The compactor also merges a new constructor, array, scalar array, string or thunk with an earlier one whose compacted bytes are equal, children included. References and big numbers are not merged this way; each distinct one is written.

## The header and the base address

The header is a packed C struct of 88 bytes:

```cpp
// Lean 4 (stock): src/library/module.cpp, olean_header, abridged, comments and preprocessor lines omitted
struct olean_header {
    char marker[5] = {'o', 'l', 'e', 'a', 'n'};
    uint8_t version;
    uint8_t flags = …;
    char lean_version[33];
    char githash[40];
    size_t base_addr;
    size_t data[];
};
```

Version 2 is the ordinary format. Version 3 adds tables of closures and of the libraries their code lives in. Lean writes it only for `CompactedRegion.save` with `allowClosures := true`, which its documentation calls experimental and which requires identical executables on both sides; the experimental snapshots of `lean --incr-save` use it. The flags record how big numbers are encoded.

The base address comes from the key:

```cpp
// Lean 4 (stock): src/library/module.cpp, lean_compacted_region_save, abridged, comments omitted
    const size_t ALIGN = 1LL<<16;
    …
        size_t base_addr = name(mod, true).hash();
        base_addr = base_addr % 0x7f0000000000;
        base_addr = base_addr & ~(ALIGN - 1);
```

The modulus keeps the address in the 47-bit user address space of x86-64, with the top terabyte left to the stack and shared libraries, and the mask rounds it down to 64 KiB, the granularity of Windows mappings. For `NatAdd`, the hash 14,920,412,306,791,009,563 leaves 94,493,452,078,363 modulo 0x7F0000000000. Rounding down to a multiple of 65,536 gives 94,493,452,075,008, which is 0x55F0F8A50000, the value in the header.

Hashing spreads modules over 127 TiB of addresses, so two regions rarely want the same range. Lean writes a file under a temporary name and renames it into place, so no reader sees a partly written file, and a process that has the old file mapped keeps its bytes.

## Module parts

A file of Lean's module system is saved as three regions, one per `OLeanLevel`: `.olean` holds the information from exported contexts, `.olean.server` the extension state the language server needs, and `.olean.private` the module's private data. One compactor writes all three, so an object shared between parts is written once, in the first part that reaches it, and later parts point into earlier ones. The reader loads them in order, each with the earlier parts as its *dependency regions*.

```lean
-- Lean 4 (stock): src/Lean/Environment.lean, writeModule, abridged, one comment omitted
def writeModule (env : Environment) (fname : System.FilePath) (writeIR := true) : IO Unit := do
  if env.header.isModule then
    …
    saveModuleDataParts env.mainModule #[
      (← mkPart .exported),
      (← mkPart .server),
      (← mkPart .private)]
    if writeIR then
      let irData := mkIRData env
      saveModuleDataParts (env.mainModule ++ `ir) #[
        (fname.withExtension "ir.sig", default),  -- to be filled by leanir instead
        (fname.withExtension "ir", irData)]
  else
    saveModuleData fname env.mainModule (← mkModuleData env)
```

With `writeIR`, the compiled IR goes into two more regions, saved under the key `M.ir` so that they get a base address of their own: `.ir`, and `.ir.sig`, written here as a placeholder for `leanir` to fill. A file outside the module system is saved as one `.olean`. Lake writes more files beside these, `.ilean` files for editors, `.trace` and `.hash` files for its rebuild decisions and `.c` files for native code, which Chapter 9 covers.

## Reading a region

Reading a region file takes five steps:

1. open the file and read its 88-byte header;
2. check the magic, the version (2 or 3) and the flags, and the githash in a toolchain built with `CHECK_OLEAN_VERSION`, which Lean's release builds enable;
3. try to `mmap` the whole file at its base address, private and copy-on-write, on Linux with `MAP_FIXED_NOREPLACE` so that an occupied range makes the call fail instead of being replaced;
4. if the mapping did not land at the base address, read the file into a heap buffer instead;
5. give the region and its dependency regions to the region reader, which returns the root object.

For an ordinary version-2 region that sits at its base address, with every dependency region at its own, the reader takes the root's address from the root word and returns it. It looks at no object:

```cpp
// Lean 4 (stock): src/runtime/compact.cpp, region_reader::read, abridged, comments omitted
    if (m_begin == m_base_addr) {
        bool needs_dep_reloc = false;
        for (region_view const & dep : m_dep_regions) {
            if (dep.begin != dep.base_addr) { needs_dep_reloc = true; break; }
        }
        if (!needs_dep_reloc) {
            object * root = *static_cast<object_offset *>(m_next);
            m_end = m_next;
            return root;
        }
    }
```

Otherwise the reader takes the slow path. It walks every object in file order, using each header's tag and size, and translates each stored pointer by the displacement of the region its target lies in: the region itself, or the dependency region whose saved range holds the address. It computes the root from the root word the same way and returns it, without writing the root word back.

The rewritten fields are the process's own memory: the heap buffer when the region's own mapping missed, or private copy-on-write pages when the region sits at its base address but a dependency moved. The file never changes.

> **Figure 8.2 — The fast path and the slow path** *(interactive)*
>
> - **Concept:** a version-2 region at its base address is used without looking at any object; anywhere else, every stored pointer is translated.
> - **Initial state:** the 240-byte region of Figure 8.1 mapped at 0x55F0F8A50000. The reader returns the root; counters read "pointer fields rewritten: 0" and "root translated: no".
> - **Control:** one toggle, "base address taken". On, the region lands at an illustrative 0x7F3A20000000, its three pointer fields light up one by one as the walk adds the same displacement to each, the returned root is drawn beside the region with the displacement added, and the counters read 3 and "yes".
> - **Caption:** The slow path translates every stored pointer; the fast path uses them as they are.
> - **By hand:** the displacement is 0x7F3A20000000 − 0x55F0F8A50000 = 0x2949275B0000. The pointer fields are the `Nat` name's string field and the `Nat.add` name's two fields: 3; the root word adds 1 translated value, 0x55F0F8A500D0 + 0x2949275B0000 = 0x7F3A200000D0; the immediate for `Name.anonymous` stays.

## Checks on read

The checks stop at the header. On the fast path, the reader takes every word of the data as the object layout the code expects: a stored pointer is used as an address, a size is believed, and a tag decides how the bytes behind it are read. A header check is not a structural check of the objects, or a check of their types. `CompactedRegion.read` is marked `unsafe`, and its documentation gives the reason: the type is erased, and "mismatched types yield undefined behavior on use."

Region files come from many places: a local `lake build`, Mathlib's own download tool, `lake exe cache get` (468 MB in 9,118 files for Mathlib at v4.36.0), or Lake's artifact cache. Lake checks a downloaded artifact against its *content hash*, a 64-bit value computed with MurmurHash64A:

```lean
-- Lean 4 (stock): src/lake/Lake/Config/Cache.lean, downloadArtifactCore
public def downloadArtifactCore (hash : Hash) (url : String) (path : FilePath) : LogIO Unit := do
  download url path
  let actualHash ← computeFileHash path
  if actualHash != hash then
    let errPos ← getLogPos
    logError s!"{path}: downloaded artifact hash mismatch, got {actualHash}"
    IO.FS.removeFile path
    throw errPos
```

A non-cryptographic 64-bit hash catches a damaged download, not a file made to match it. The definition of Lake's `Hash` carries the comment "TODO: Use a secure hash rather than the builtin Lean hash function", and Lake's help text explains that, since it "does not currently use cryptographically secure hashes", uploads to a cache are scoped "to avoid clashes".

The question matters most for `leanchecker` ([Chapter 6](../06-kernel/index.md#leanchecker-lean4export-and-the-lean-kernel-arena)). Its purpose is to check again the declarations stored in `.olean` files, and it reads those files through this reader before it checks anything. Its documentation is modest about the result: it is "not an external verifier".

> **Core invariant:** Lean's region reader checks a file's header, not its objects or their types. An `.olean` file is as trustworthy as whatever produced it.

## The design space of persistent heaps

Persisting a heap is an old problem, and the designs differ in where they spend effort: writing, reading, or checking.

- **Heap images and compact regions.** Smalltalk images and the saved states of Poly/ML map a whole heap back ([Chapter 3](../03-environment/index.md#the-design-space-of-module-loading)). GHC's compact regions are Lean's closest relative: an immutable value copied into one region that can be written out and imported, with its pointers fixed up on import, which fails when the data "was corrupt or it had pointers that could not be adjusted" (Yang and others, 2015).
- **Zero-copy formats with validators.** Cap'n Proto and FlatBuffers lay data out to be read in place, with offsets in place of absolute pointers. Cap'n Proto's reader checks bounds as it follows each offset, and FlatBuffers provides a verifier to run over a buffer from outside before reading it. Programs then read the data through generated accessors, not as the language's own objects, while Lean code needs real Lean objects.
- **Pointer-free encodings.** A format without pointers can be checked completely before use, at the cost of decoding every object in every process. Lean's export format (Chapter 6) is one; slean's value store is another.
- **Content addressing.** Git names every object by a cryptographic hash of its contents, and Bazel's remote cache stores build inputs and outputs in a content-addressable store, so a reader checks an object against its name alone.
- **Checksums, cryptographic hashes, MACs and signatures.** A checksum catches accidents. A cryptographic hash also catches tampering, provided the expected value comes from somewhere trusted. A *message authentication code* (MAC) shows that someone holding a secret key produced the bytes, and a signature shows it with a key anyone can check.
- **Replay or re-verification.** A cache of results either replays them, trusting that it returns the bytes it stored, or checks them again on every use, as a kernel re-checks a proof term.

Cap'n Proto also bounds how many words a reader may traverse, "for security reasons": pointers that alias can make a small message expand enormously when traversed. A validator has to bound its own work as well as reject bad data.

Three shortcuts fail for measured reasons:

- **Validating every region in every process.** A walk over all 55,625 Mathlib regions costs minutes of CPU: walking them all again took one run 188 s of task clock, against 9.7 s when they were recorded as validated. slean records the file versions it has validated and skips the walk for them.
- **Decoding a pointer-free format in every process.** At about 300 CPU-seconds and 5 GB per process for `import Mathlib`, a build with many parallel workers would decode the same modules many times over. slean decodes a module into a per-user cache of regions and maps it from there.
- **Generic compression alone.** `tar` with `zstd -19 --long` packs `Init`'s module files into 96 MB, where slean's value store needs 28 MB, about 3.4 times less. A compressor finds repeated byte sequences, but it cannot tell that two objects in different files are the same object, while the store keeps each distinct object once and codes references without addresses.

## Storage in slean

slean reads and writes the `.olean` files Lean writes, byte for byte, and adds four mechanisms around them:

1. **Validation, on.** A data region's objects are checked before slean follows their references: each object's header and invariants, and every object-reference field, which must hold an immediate, the start of an earlier object of the region, or the start of an object in a dependency region. Closures, thunks, tasks, references, promises and version-3 regions are refused in data files. A refused file is an I/O error; slean's Lake treats the module as not built and builds it again when its source is available.
2. **The value store.** A whole closure of modules is stored as one pointer-free, hash-consed object graph in three columns, plus a module table, from which every module file is re-created byte for byte. It is the payload of slean's `.slean` files.
3. **`.slean` files and the region cache.** `lean` reads a module from a directory's store, or from the module's own `.slean` when it has no `.olean`, and maps its regions from a per-user cache that it fills on first use. Lake writes `.slean` files only when asked to.
4. **Distribution and a proof-term cache, both opt-in.** Prebuilt stores are named by their BLAKE3 digest and checked against an index before use, and cached proof terms are checked by the kernel before they are used.

> **Figure 8.3 — What each path into memory checks** *(static)*
>
> - **Concept:** stock Lean checks a file's header, and Lake also checks the 64-bit hash of an artifact it downloads; slean also checks a data region's objects before following their pointers.
> - **Content:** four rows of boxes, left to right. Stock `lean`, local file: "read header" (magic, version, flags, githash), "map", "fast path" (no object checked). Stock Lake, downloaded artifact: "download", "64-bit content hash", then the same row as a local file. slean, `.olean`: "read header", "map", then "structural walk" or "known identity" (a sealed record, learned from an earlier walk or from slean's own construction of the file), then "use". slean, store: "size and BLAKE3 digest" (downloads only), "decode" (references in range, derived fields recomputed), "re-compact", "record the written regions", "map from the region cache". Each box carries what it checks in small type.
> - **Caption:** slean adds a structural check, or a sealed record of a structural result, before a data region's references are followed.
> - **By hand:** a stock local import checks 1 thing, the header; a Lake download checks 2, its hash and then its header; slean's `.olean` row checks the header and then the objects or their record; a downloaded store is checked against its digest, decoded with checks, and its regions written by slean itself.

> **Core invariant:** slean follows the object references of a data region only once that version of the file is known to be structurally valid: walked in this process, found in the sealed record, which learns a file version from a walk or from slean's own construction of the file, or constructed by slean from decoded objects. Import images are authenticated by a MAC over their bytes, and saved snapshots by a seal over their file identity.

## The deep dives in this chapter

1. **[Region validation](01-validating-regions.md)**: what the validator checks, the data policy, what happens to a refused file, and the sealed record of validated file versions.
2. **[The value store](02-value-store.md)**: objects numbered in first-occurrence order, three columns, references coded by prediction, byte-identical re-creation and delta stores.
3. **[`.slean` files and the region cache](03-native-format.md)**: the container, the order in which `lean` looks for a module, and the conditions under which locally written regions are mapped without a walk.
4. **[Content-addressed distribution and a proof-term cache](04-distribution-and-proof-cache.md)**: verified downloads of prebuilt stores, and a cache whose hits the kernel checks.

## Sources

- Lean 4 v4.36.0:
  - [src/library/module.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/module.cpp): the header, the base address, writing and reading region files.
  - [src/runtime/compact.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/compact.cpp): the compactor, maximal sharing, and the region reader's fast and slow paths.
  - [src/Lean/CompactedRegion.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/CompactedRegion.lean): `CompactedRegion.save` and `read`, their keys, `allowClosures` and why they are `unsafe`.
  - [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean): `ModuleData`, `OLeanLevel`, `writeModule` and the reading of a module's parts.
  - [src/CMakeLists.txt](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt) and [.github/workflows/build-template.yml](https://github.com/leanprover/lean4/blob/v4.36.0/.github/workflows/build-template.yml): the `CHECK_OLEAN_VERSION` option, which release builds enable.
  - [src/Lean/Shell.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Shell.lean): `--incr-save`.
  - [src/LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean): `leanchecker` and its documentation.
  - [src/lake/Lake/Build/Trace.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/Trace.lean), [src/lake/Lake/Config/Cache.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Config/Cache.lean), [src/runtime/hash.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/hash.cpp) and [src/lake/Lake/CLI/Help.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Help.lean): Lake's content hash, its check of downloads, MurmurHash64A and the cache scopes.
- slean:
  - [specs/017-olean-environment/spec.md](https://github.com/vjeux/slean/blob/main/specs/017-olean-environment/spec.md): byte-identical module files and validated region files.
  - [specs/018-database/spec.md](https://github.com/vjeux/slean/blob/main/specs/018-database/spec.md): the value store, its sections and delta stores.
  - [specs/038-slean-native-format/spec.md](https://github.com/vjeux/slean/blob/main/specs/038-slean-native-format/spec.md): `.slean` as a native format, the region cache and the cost of decoding in every process.
  - [specs/037-slean-cdn/spec.md](https://github.com/vjeux/slean/blob/main/specs/037-slean-cdn/spec.md): content-addressed objects and the size comparison with generic compression.
  - [crates/slean-olean-abi/src/validate.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/validate.rs) and [crates/slean-olean-abi/src/valid_cache.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/valid_cache.rs): the validator and its record.
  - [crates/slean-db/src/values.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/values.rs) and [crates/slean-db/src/native.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/native.rs): the value store and native `.slean` reading.
  - Change records: [aa3dfa25c](https://github.com/vjeux/slean/commit/aa3dfa25c) (Mathlib's 55,625 parts, 7.86 GB) and [6df78c219](https://github.com/vjeux/slean/commit/6df78c219) (a run that walked every region again).
- Projects and papers:
  - Edward Z. Yang, Giovanni Campagna, Ömer Ağacan, Ahmed El-Hassany, Abhishek Kulkarni and Ryan Newton, [*Efficient communication and collection with compact normal forms*](https://api.crossref.org/works/10.1145/2784731.2784735), ICFP 2015, 362–374; DOI 10.1145/2784731.2784735, linked to its Crossref bibliographic record.
  - [libraries/ghc-compact/GHC/Compact/Serialized.hs](https://github.com/ghc/ghc/blob/6d779c0fab30c39475aef50d39064ed67ce839d7/libraries/ghc-compact/GHC/Compact/Serialized.hs): GHC's import of compact regions.
  - [c++/src/capnp/message.h](https://github.com/capnproto/capnproto/blob/1a0e12c0a3ba1f0dbbad45ddfef555166e0a14fc/c%2B%2B/src/capnp/message.h): Cap'n Proto's traversal limit.
  - [include/flatbuffers/verifier.h](https://github.com/google/flatbuffers/blob/595bf0007ab1929570c7671f091313c8fc20644e/include/flatbuffers/verifier.h): FlatBuffers' verifier.
  - [Documentation/technical/hash-function-transition.txt](https://github.com/git/git/blob/777489f9e09c8d0dd6b12f9d90de6376330577a2/Documentation/technical/hash-function-transition.txt): Git as a content-addressable file system.
  - [build/bazel/remote/execution/v2/remote_execution.proto](https://github.com/bazelbuild/remote-apis/blob/9e084d0e43e717128ee72b5be584a7ba33e8006b/build/bazel/remote/execution/v2/remote_execution.proto): Bazel's content-addressable storage.
