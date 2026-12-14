# Import images

*Chapter 3, deep dive 2. Status: on; an image is saved when its key recurs in a later build, under the conditions below.*

Two processes that import the same modules with the same options build the same environment. Stock Lean builds it from scratch in each of them: 3.22–3.37 s and 6.85 GB for `import Mathlib`. An *import image* saves the finished environment once and maps it back in every later process with the same imports.

With region archives (the [third deep dive](03-region-archives.md)), an image hit makes the same `import Mathlib` take 0.87–0.95 s, of which loading the image itself takes 8 ms. Resident memory on a hit is 2.5 GB.

## An environment as a compacted region

An `.olean` file is a compacted region: Lean objects laid out contiguously, persistent, mapped in place ([the backbone](index.md#module-data)). An import image is the same kind of file, written over the live heap after `finalizeImport` and the extension loop have finished.

The environment points into the modules' regions everywhere: its constant map holds the constants those regions contain. The image does not copy them. It is compacted with the modules' regions as *dependency regions*: a pointer into one of them is written as is, and only the objects the import built are copied into the image.

Two differences from an `.olean` matter:

- An image may contain closures, because extension states hold functions.
- Every object in the image is persistent, as Lean's own `Runtime.markPersistent` leaves an imported environment, so mapping it back creates no reference-counting work.

## What the key covers

An image is valid only for an import that would build exactly the same environment. Its key is a 128-bit digest of everything `finalizeImport`'s result depends on:

- the import list, the options, the trust level and the caller's flags, such as the import level;
- the module closure, in import order;
- for every region file, its path, size, modification and change times, device, inode and base address;
- the running binary and the libraries it has loaded.

The digest is two independent SipHash-1-3 streams over these fields. Including the inode and change time means that a module rebuilt in place, even with the same size and modification time, changes the key.

> **Core invariant:** an image is used only when every input that could change the environment is identical, so a hit returns the environment the import would have built.

## When to save

Saving an image costs a compaction of the whole environment. Saving on every miss would charge that to every one-off import, such as a test file that imports an unusual set of modules once. A save happens only when all of these conditions hold:

1. **The import is the process's first.** A later import's environment reaches the objects of the imports before it, so its snapshot would walk them all: a re-import in one process walked 55,100,874 objects, 1.96 GB, against 1,918,879 objects, 86 MB, for the same set in a fresh process.
2. **The key has recurred.** The first miss of a key leaves only a small `.seen` marker that records the build it came from. Within a build, a later miss saves only if it comes from a different build, so a second module of the same build importing the same set does not count as a recurrence. Outside a build, the second sighting is a recurrence.
3. **The key is not marked unsaveable.** An environment that cannot become an image, for example because it contains objects the compactor cannot write, leaves an `.unsaveable` marker, and the key is never compacted again.
4. **No other process is saving the key.** A saver first creates `<key>.saving` with `O_EXCL`, and only the process that created it saves; the others continue without waiting. A lock older than 30 minutes, whose saver presumably died, is taken over.

A setting overrides the policy for special uses: always save on the first miss, only load, or disable images. The image directory is kept under a size limit, 20 GiB by default, by evicting the least recently used images. A miss, a refused or truncated file, or any failed condition falls back to Lean's own import.

## Saving in the background

Compacting the environment of `import Lean` took the importing process 1.5 s of CPU and wall time when done in line. On Linux, slean saves from a child process instead, on a copy-on-write snapshot of the importer, and the import continues as soon as the first child exits.

A fork is safe only if no other thread holds a lock that the child might need. slean parks the runtime's task workers for the fork and checks, from `/proc/self/status`, that the process has exactly the threads it knows to hold nothing. The child forks again and exits at once, so the saving grandchild is reparented and leaves no zombie, and it ends itself after 10 minutes in case it waits on a lock anyway. When these conditions do not hold, or background saving is disabled, the save runs synchronously in the importer.

## An image is data, never code

A file in a cache directory is input, and mapping it into a process that then follows its pointers would be an attack surface. slean validates an image at save time and seals it, and a load accepts only a sealed file.

**Integrity.** The file ends with an HMAC-SHA256 of everything before it, under a per-user key created with mode 0600 on the first save. A corrupted or truncated file, a file written by someone without the key, or any byte changed after the save is refused. The seal establishes origin and integrity under that key: the file is one this user's saver wrote. It is not a proof that the environment inside is semantically correct, nor an attestation of the modules it was built from.

**Verification markers.** Checking the MAC reads the whole file. After a successful check, the loader writes `<key>.ok`, an HMAC of the image file's identity under the same key. A later load whose marker matches the file's current identity skips the full MAC check; any change to the file changes its identity, so a modified image goes through the full check again. An image file is used only when its owner is the current user and neither group nor others can write it.

**Code.** A closure's code pointer is never taken from the file. An image can contain closures, but it lists the functions they point at by name; each name must be an exported Lean function, and each is resolved through the loading process's own symbol table. Every closure must point at one of those addresses, or the image is refused, and an environment with closures over any other code is not saved.

**Structure.** At save time, every object must lie inside the image with a known tag, a consistent size and a count of 0. Every pointer must be an immediate, a pointer to an earlier object of the image, or a pointer into a dependency region. The compactor writes children before parents, so the graph is acyclic, and strings, big numbers and thunks are checked for their own invariants.

What stays trusted is the dependency regions themselves, the `.olean` files, which are validated by their own reader.

## Placing the image in the address space

A compacted region is written for a base address, and it maps fastest when that address is free. The image's address is derived from a hash of its key, so it is effectively random per binary.

That address can overlap one of the thousands of dependency regions. The image's own pointers into that range would then be indistinguishable from pointers into the dependency, and validation rightly refuses the image: "pointer … in the object at … is not an earlier object of the image".

With an address taken from the key's hash alone, about one binary in fifty could never save the `import Mathlib` image, and each of its runs paid a failed compaction of about 5 s. slean instead tries a sequence of candidate addresses derived from the key and takes the first whose window, 1 GiB or twice the image's size, overlaps no dependency region. An image whose first candidate was free keeps its address.

## Relocating after a dependency moves

The opposite problem occurs at load time. A dependency region whose base address is already taken in the new process, for example by the heap, is read and relocated to another address. The image's pointers into that region must then follow it.

In about one run in five, two to four of `import Mathlib`'s 55,625 regions are displaced this way. Walking the whole image to fix its pointers reads 237 MB and takes about 335 ms.

slean records, at save time, the offset of every word in the image that points into a dependency region: 4.5 million words for Mathlib, 18 MB more on disk and 83 ms more at save. A load with displaced regions maps the image as if they were at their bases and fixes only the words that point into them, in 36–52 ms. Hits with displaced regions take 0.95–0.97 s instead of 0.87–0.95 s.

**Figure 3.4 — Fixing an image's pointers after a dependency region moves**

Only the recorded words that point into the moved region are rewritten.

<!-- figure-spec
kind: interactive (control: one toggle "dependency region C at its base / displaced")
shows: the image as a strip of words; three dependency regions A, B, C below it; arrows from image words into the regions; when C is displaced, the arrows into C turn rust and are redrawn to C's new address, and only those words are highlighted as rewritten.
data: illustrative: 20 image words, 6 pointing into A, 4 into B, 3 into C.
check: displacing C rewrites exactly 3 words.
-->

## Image save refusal

An image that cannot be saved leaves no trace in an ordinary import, which emits no error and simply falls back to the full path. If an extension's state holds a closure over a function that is not an exported Lean function, the code check refuses to save the image, and every `import Mathlib` then costs 23.6 G instructions instead of a 2.5 G hit.

A failed save is recorded in the image log when that log is enabled, and a key whose environment can never be saved is marked unsaveable so that its compaction is not retried.

## Rules for caching a computed environment

- **Key on every input**, including file identities beyond size and modification time, the binary and its libraries.
- **Treat the cache as untrusted input.** Seal it with a key the attacker lacks, and never take code pointers from it.
- **Make a refused save visible.** A cache that silently stops saving only shows up as lost time.

## Sources

- slean: [crates/slean-image/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-image/src/lib.rs) (keys, the save conditions, the save lock, background saving, placement, relocation tables) and [crates/slean-image/src/verify.rs](https://github.com/vjeux/slean/blob/main/crates/slean-image/src/verify.rs) (sealing, verification markers, the code check, structural validation).
- Lean 4 v4.36.0: [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean) (`finalizeImport`, the inputs an image must cover).
- Measurements, as reported in commits [0829ea482](https://github.com/vjeux/slean/commit/0829ea482) (relocation tables and hit times), [53c16449f](https://github.com/vjeux/slean/commit/53c16449f) (image placement) and [c2d690adc](https://github.com/vjeux/slean/commit/c2d690adc) (the hit check).
