# Region validation

*Chapter 8, deep dive 1. Status: on. slean checks the objects of every data region it reads, `.olean` parts, `.ir` files, REPL pickles and index caches, before it follows their pointers. `SLEAN_OLEAN_VALIDATED=0` turns off the persistent record of validated files.*

## Inputs and outputs of the walk

The backbone showed that Lean's reader checks a region's header and nothing else. slean's reader takes the same files and the same mapping, and adds one step before the first stored pointer is followed: a walk over the region that either returns where every object starts or refuses the file.

The walk's input is the region's data section as it lies in memory, the base address it was written for, and the regions it may point into. Its output is a bitmap of object starts, kept for later regions that point into this one, or a refusal that names the offset of the object at fault. The walk reads the stored values before any relocation, so the same check serves the fast path and the slow path.

## One pass in file order

The compactor writes an object after the objects of the same region it points to. In a well-formed region, every pointer between the region's own objects therefore refers backward, to an object that starts earlier. That makes one linear pass enough:

1. read the next object's header at the current offset;
2. check the header and the object's own invariants, and compute its size from them;
3. check every object-reference field the object holds against the objects seen so far;
4. mark the object's start in the bitmap, and move to the next 8-byte boundary after the object.

The bitmap has one bit per 8-byte word of the data section. A reference into the region passes only if it lands on a bit already set: the start of an earlier object, not its middle and not a later object.

```rust
// slean (Rust): crates/slean-olean-abi/src/validate.rs, walk, the pointer check, abridged
        if let Some(off) = v.checked_sub(base).filter(|o| *o < len as u64) {
            let off = off as usize;
            return if off < at && starts.get(off) {
                Ok(())
            } else {
                Err(format!(
                    "a pointer to {v:#x}, not an earlier object of the region"
                ))
            };
        }
```

In the `Nat.add` region, the root word is the one forward reference: it comes first and names the object written last. In general a root word may also hold an immediate, for a region whose root is a scalar, or point into a dependency region. The walk checks it after the last object, when every start is known. A data section shorter than one word is refused at once, and so is an object header cut off by the end of the file.

> **Figure 8.4 — Validating the `Nat.add` region** *(interactive)*
>
> - **Concept:** a pointer passes only if it lands on the start of an earlier object, which one bitmap of starts decides.
> - **Initial state:** the 152-byte data section of the backbone's `Nat.add` region, drawn as 19 words, with the root word at data offset 0 and objects starting at data offsets 8, 48, 80 and 120. The bitmap row below it is empty, and a cursor sits before the first object.
> - **Control:** one slider, "objects walked", from 0 to 4, then "root". Each step lights the object's bit and draws its pointer checks: the `Nat` name's string field reaching bit 1; the `Nat.add` name's fields reaching bits 6 and 10; finally the root word reaching bit 15, and the result "validated".
> - **Caption:** One bit per word tells an object's start from its middle.
> - **By hand:** the data section is 240 − 88 = 152 bytes, 152 / 8 = 19 words. The starts 8, 48, 80 and 120 are words 1, 6, 10 and 15. When the `Nat` name at word 6 is checked, bit 1 is already set; when the `Nat.add` name at word 15 is checked, bits 6 and 10 are; the root, checked last, points at word 15.

## What each object must satisfy

Every object must be persistent, with the reference count 0; a counted object would be decremented by Lean's code and freed into the middle of a mapping. Its tag must be one the runtime knows, and its size must keep it inside the region. Each kind of object then has its own invariants:

- **Constructors** must be large enough for the number of pointer fields their header claims.
- **Arrays** must have a size no larger than their capacity, and every element is a pointer to check.
- **Scalar arrays** must have an element size of 1, 2, 4 or 8 bytes and a size within their capacity.
- **Strings** must fit in the region, end with a 0 byte, be valid UTF-8, and hold exactly as many characters as their cached length says.
- **Big numbers** must keep their digits immediately after the object, where the compactor puts them.

Each rule protects a reader that trusts the field. Lean's string functions trust the cached size and length, the array functions the size, and the big-number routines the digits pointer, so a field that lies would send them outside the object.

## Data, not code

Five kinds of object hold code or mutable state: closures, thunks, tasks, references and promises. A closure holds a code address, and the other four can lead to code or to state that a later write would change. None of them occurs in an ordinary `.olean` file, which holds pure algebraic data, so the validator's *data policy* refuses them:

```rust
// slean (Rust): crates/slean-olean-abi/src/validate.rs, walk, abridged
            CLOSURE | THUNK | TASK | REF | PROMISE if !policy.allow_code => {
                return refuse(
                    off,
                    format!("an object with tag {tag} (code or mutable state) in a data region"),
                );
            }
```

A version-3 region is refused whole, since its purpose is to carry closures. Two kinds of file follow a separate path: import images, authenticated by a MAC over their bytes ([Chapter 3](../03-environment/02-import-images.md)), and `--incr-save` snapshots that carry this user's seal over their file identity, written when slean saved them, and that have not changed since. Those are read under the image policy, which admits the five kinds.

> **Core invariant:** a region that passes the walk under the data policy holds no code address, and each of its object-reference fields holds an immediate or the start of an object of the region or of a dependency region.

## Pointers into earlier parts

The parts of a module point into each other: `.olean.server` into `.olean`, `.olean.private` into both, `.ir` into `.ir.sig`. A pointer that leaves the region must therefore land on an object start in one of its dependency regions, which needs that region's bitmap of starts.

The bitmaps are kept with the loaded regions, shared between the reads that need them, and assembled into a sorted list of *dependency views* once per list of dependencies. A pointer outside the region is looked up by binary search over the views' base addresses.

Rebuilding those views at every read is the alternative that fails. For a search index that reads 11,125 small regions, each with every region of its import as a dependency, it made a tree build of `import Mathlib` take 38–46 s instead of 9.3 s at 4 jobs, 34% of it in the walk and 31% in looking up, sorting and dropping per-call lists of views.

## Refused files

A region that fails a check is refused with an ordinary I/O error that says the region was refused and gives the reason; a refusal found by the object walk also names the offset of the object at fault. The reader follows none of the region's references.

What happens next depends on the reader:

1. `lean` reports the error for the import, as it reports a missing file.
2. slean's Lake checks a module's parts with the same validator before it counts them as built. A module whose files do not validate counts as not built, and Lake runs `lean` on its source again, which helps only where the source is present and compiles.
3. A process that maps regions from an archive or a database takes a recorded region only if that version of its file was validated before; otherwise it reads the file and validates it as any other.

A rebuilt file is walked on its first read, like any other file `lean` writes.

## The record of validated files

Walking costs time: every object of every region is read. `lean` on an empty file imports about 2,000 regions from `Init`, and `import Mathlib` 55,625. slean therefore records which file versions passed, by *file identity*: the device, the inode, the size, and the modification and change times, each to the nanosecond, together with the policy.

```rust
// slean (Rust): crates/slean-olean-abi/src/valid_cache.rs, words
fn words(id: &FileId, policy: Policy) -> Words {
    [
        id.size,
        id.mtime as u64,
        id.mtime_ns,
        id.ctime as u64,
        id.ctime_ns,
        id.dev,
        id.ino,
        u64::from(policy.allow_code),
    ]
}
```

The change time is what makes the identity useful. A program can set a file's modification time to any value, but on an ordinary file system every write or rename gives the file a new change time, which cannot be set back. So a file whose bytes changed after its validation has a new identity and is walked again. Lean's writer renames new files into place, and a mapped file keeps its bytes even when a new version replaces its name.

Each entry on disk is sealed with HMAC-SHA256 under a per-user key. The key lives in the user's configuration directory, outside the cache directory, readable by its owner only. Whoever can write the cache directory can add entries, but cannot make one whose seal verifies. A seal authenticates the statement of whoever holds the key, that this file identity was found structurally valid; it says nothing about who produced the file.

A lookup searches three places in order:

1. the identities this process has validated or checked already, held in memory;
2. the log's entries, read into a hash map when the process first needs the record;
3. the sorted index, mapped once and searched by binary search.

A disk entry's seal is checked the first time it is used, and the identity then joins the in-memory set. An identity recorded under the data policy also satisfies a lookup under the looser image policy.

> **Figure 8.5 — The validation record** *(static)*
>
> - **Concept:** validated identities go to an append-only log, which is merged into a sorted index when it fills; a lookup tries the process's own set, then the log, then the index.
> - **Content:** left, a log file of entries, each drawn as seven identity words, one policy word and a 32-byte seal, with an arrow "past 1 MiB: merge" to a sorted index on the right, whose entries add the number of the merge that added them. Above both, the process's in-memory set. A lookup arrow visits the set, then a hash map built from the log, then a binary search of the index, with "check the seal" on the two disk paths.
> - **Caption:** No table of the full index is built: the index is mapped and searched in place.
> - **By hand:** a log entry is 8 × 8 + 32 = 96 bytes and an index entry 96 + 8 = 104. A full log holds 2²⁰ / 96 ≈ 10,922 entries. The index keeps at most 2¹⁹ = 524,288 identities, 524,288 × 104 = 54,525,952 bytes, about 54.5 MB.

Recording is best effort. After a successful walk, slean appends the identity to the log; a record that cannot be written only means the file is walked again in a later process. `SLEAN_OLEAN_VALIDATED=0` keeps no record on disk, and each process remembers only what it validated itself.

When the log passes 1 MiB, the process that notices merges it into the index: every identity of both, the newest entry of each, sorted. Past 524,288 identities, those of the oldest merges are dropped, never the whole record. A record that started over when it filled made one run walk all of Mathlib's 55,625 regions again: 188 s of task clock against 9.7 s with the record. Dropping the oldest merges costs at most one walk of each file they covered, the next time it is read.

## Files slean writes itself

A record entry is a structural result for one file identity, and slean learns it in one of two ways: from a walk, or when it constructs the file itself. The second applies to files slean writes from objects it decoded, since the compactor's output is well formed by construction:

- module files hydrated from a value store, as the next deep dive describes;
- regions written into the per-user region cache from a `.slean` file, the subject of the third deep dive.

Any later change to such a file gives it a new identity that the record does not hold. Files that `lean` writes during an ordinary build are walked on their first read, and their identities then hit in later processes like any other walked file.

## Limits of validation

- **The first read of each file version pays for a walk.** A fresh toolchain or a fresh download is walked by the first process that reads it, and again by a later process if the record could not be written.
- **The record is per user.** Another user's validations do not count, since the seals use a key only its owner can read.
- **Validation is structural.** It establishes that every pointer reaches an object and that no object holds code. It does not establish that an object has the Lean type its reader expects, or that a well-formed file describes true declarations; checking declarations is the kernel's job.
- **Images and snapshots follow other rules.** Regions that may hold code are accepted only with this user's MAC or seal.

## Sources

- slean:
  - [crates/slean-olean-abi/src/validate.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/validate.rs): the walk, the bitmap of starts, the object rules and the data and image policies.
  - [crates/slean-olean-abi/src/valid_cache.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/valid_cache.rs): file identities, HMAC-SHA256 seals, the key, the three-step lookup, best-effort recording and the log merged into a sorted index.
  - [crates/slean-olean-abi/src/reader.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/reader.rs): the reader, version-3 regions, dependency views, the refusal error and `parts_validate`.
  - [crates/slean-lake/src/build/module_misc.rs](https://github.com/vjeux/slean/blob/main/crates/slean-lake/src/build/module_misc.rs): Lake's check of a module's parts.
  - [specs/017-olean-environment/spec.md](https://github.com/vjeux/slean/blob/main/specs/017-olean-environment/spec.md): validated region files and the decision to regenerate refused ones from source.
  - [specs/003-memory-safety/spec.md](https://github.com/vjeux/slean/blob/main/specs/003-memory-safety/spec.md): no code execution when loading files.
  - Change records: [f7d8e6187](https://github.com/vjeux/slean/commit/f7d8e6187) (dependency views built once per dependency list, with the tree-build measurement) and [6df78c219](https://github.com/vjeux/slean/commit/6df78c219) (the log merged into a sorted index, with the run that walked every region again).
- Lean 4 v4.36.0:
  - [src/runtime/compact.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/compact.cpp): the compactor's order and the stock reader.
  - [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h): object headers, tags and the layouts of strings, arrays and big numbers.
