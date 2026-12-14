# Region archives and constant maps

*Chapter 3, deep dive 3. Status: constant maps on; region archives on where an archive has been built.*

Before any of an import's data structures exist, the process has to map the modules' files. In the Mathlib build measured here, `import Mathlib` maps 55,625 region files: the `.olean`, `.olean.server`, `.olean.private`, `.ir` and `.ir.sig` parts that its 9,135 modules have, plus Lean's core library ([the backbone](index.md#the-cost-of-import-mathlib)). Not every module has every part.

This article covers two costs that grow with the number of files and objects rather than with the work the file does: the system calls that map each region, and the page faults that building the constant maps triggers.

## The cost of mapping one region file

Each region file is mapped with the same sequence of system calls:

1. `openat` the file;
2. `fstat` it, to learn its size;
3. read its header, which records the base address the region was compacted for;
4. `mmap` it at that address;
5. `close` the descriptor.

Each step is cheap, but the sequence runs 55,625 times. On the measured `import Mathlib`, these calls account for about 1.3 s of the import's 1.5 s of system time; stock Lean maps its files with the same per-file pattern.

## One archive per library directory

A *region archive* is one file per library directory, `<dir>/.slean-regions`, that holds every region file under that directory:

- each region's bytes, unchanged, at a page-aligned offset, so that it can be mapped straight from the archive at its base address;
- a record per region with its source file's identity: size, modification and change times, device and inode;
- a table of names, sorted by path relative to the directory.

The copies are made with `copy_file_range`, which shares blocks instead of copying them on file systems that support it. An archive is written to a temporary file and renamed into place, so readers never see a partial one.

The layout is fixed and little-endian:

| Part | Contents |
|---|---|
| header, one page (4 KiB; 16 KiB on Apple Silicon) | the magic `"SLREGION"`, a version, the entry count, and the offsets and sizes of the record table and the name table |
| region data | each region's bytes, unchanged, at a page-aligned offset |
| records, 80 bytes each, sorted by path | name offset and length, size, base address, data offset, modification time, change time, device, inode |
| names | the paths relative to the directory |

**Figure 3.5 — Layout of a region archive**

One header page, the regions at page-aligned offsets, then the records and the names.

<!-- figure-spec
kind: static
shows: a long horizontal strip for one archive file: a header page, three region blocks of different lengths each starting on a page boundary (padding drawn hatched), the record table and the name table; arrows from one 80-byte record to its region's data offset and to its name.
data: illustrative sizes: regions of 3, 1 and 6 pages; records 3 × 80 bytes.
check: every region starts at a multiple of the page size.
-->

When the import needs a region, the reader looks for it in the nearest directory's archive, opened once per directory. It checks the source file with one `stat` and maps the region from the archive's single descriptor. The header checks and everything after them are exactly those of the file path.

> **Core invariant:** an archive entry is used only while its source file has the identity the entry recorded. A region whose file changed, for example because Lake rebuilt the module, is read from its file, so one rebuilt module never disables the rest of the archive.

The same fallback covers a region whose base address is already taken in the process: it is read from its file and relocated, as without an archive.

## Measured effect of archives

| Workload, without import images | Stock Lean | slean, region files | slean, archives |
|---|---|---|---|
| `import Lean`, whole process | not measured | 0.71 s | 0.54 s |
| `import Lean`, `openat` calls | not measured | 12,135 | 329 |
| `import Lean`, system time | not measured | 0.33 s | 0.15 s |
| `import Mathlib`, whole process | 3.22–3.37 s | 3.43–3.49 s | 2.59–2.65 s |
| `import Mathlib`, system time | not measured | 1.5 s | 0.6 s |

*Same machine, runs interleaved.*

Building the archive for Mathlib's library directory takes 142 s cold, for 43,655 regions and 5.95 GB. On a file system without shared blocks, such as ext4, the archive doubles the space the library uses, so archives are built explicitly rather than by the first import that could use one.

**Figure 3.6 — Mapping regions from files and from an archive**

The per-file system calls for five regions: five opens and five closes, or one open for the whole directory.

<!-- figure-spec
kind: interactive (control: one toggle "region files / archive")
shows: a directory with five region files on the left and the process's address space on the right; with "region files", five open/fstat/read/mmap/close sequences drawn as five arrows each labeled with its five calls; with "archive", one open of `.slean-regions`, five stat calls on the source files, and five mmap arrows from the one archive descriptor to the same five base addresses.
data: illustrative: 5 regions; a simplified per-file accounting that leaves out the archive's one-time setup (mapping its tables), not a trace of every system call.
check: files: 25 calls (5 × 5); archive: 1 open + 5 stat + 5 mmap = 11 calls, and the regions land at the same addresses in both.
-->

## Reference counts on every constant

Once the regions are mapped, `finalizeImport` builds the constant maps from every module's `constNames` and `constants` arrays. A map of counted objects takes a reference on each key and value it stores, and the obvious map builder does exactly that for every entry.

Those objects live in compacted regions, and every object in a region is persistent, with a count of 0. Incrementing a persistent object's count does nothing, but finding that out means reading its header:

```c
// Lean 4 (stock): src/include/lean/lean.h, lean_inc_ref_n, abridged
    if (LEAN_LIKELY(lean_is_st(o))) {
        lean_internal_add_rc(o, n);
    } else if (lean_is_unstuck_mt(o)) {
        …
    }
```

Both tests read `m_rc`, and a persistent object takes neither branch. A region is mapped, not read, so its pages are loaded only when touched. Reading the header of every `ConstantInfo` touches nearly every page of every imported `.olean`, and each first touch is a page fault that brings the page into memory.

A module's data read from a region is persistent throughout, and the objects it reaches are persistent too. slean therefore checks persistence once per module, on the module's own header, which the import has already read:

```rust
// slean (Rust): crates/slean-olean-abi/src/import.rs, build_maps, abridged
                for (mi, &d) in data.iter().enumerate() {
                    let (ns, cs) = (names(d as Obj), consts(d as Obj));
                    let counted = !lean_is_persistent(d as Obj);
```

Entries of persistent modules take no reference, and the map remembers which entries are counted. Module data built in memory takes the ordinary path, one reference per key and value, even where some of the values it reaches are persistent.

The builder still reads what it needs. Inserting a name needs its hash, which is read from the name object unless a knowledge database supplied the hashes, and a duplicate name is inspected under the rules of the backbone. What disappears is the per-entry reference-count read of the constants.

> **Trade-off:** the map keeps one flag per entry, in exchange for never reading the headers of persistent constants to update their counts.

## Measured effect of uncounted entries

| `import Mathlib`, without images, with archives | Counting every entry | Persistence checked per module |
|---|---|---|
| peak resident memory | 7.01–7.02 GB | 4.65–4.66 GB |
| wall time | 3.18–3.20 s | 2.99–3.01 s |
| system time | 0.81–0.86 s | 0.66–0.69 s |
| user-mode instructions | 9.93 G | 9.91 G |

*Mathlib built for Lean v4.36.0, warm page cache, same machine, runs interleaved.*

The instruction count barely changes; the measured difference is in system time and in resident memory, which falls by 2.36 GB.

## Rules for importing many mapped files

- **Count system calls per file.** At tens of thousands of files, a constant number of calls per file dominates; one archive per directory replaces them with one open.
- **Validate archive entries against the source file's identity**, and fall back per file, so a stale entry costs one file rather than the archive.
- **Avoid touching a mapped object to learn something its container already says.** A count update or a persistence check on every object brings its page into memory.

## Sources

- Lean 4 v4.36.0: [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean) (`importModulesCore`, `finalizeImport`) and [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h) (`lean_inc_ref`, `lean_is_persistent`).
- slean: [crates/slean-olean/src/archive.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean/src/archive.rs) (the archive format and builder), [crates/slean-olean-abi/src/reader.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/reader.rs) (reading regions from archives and files) and [crates/slean-olean-abi/src/import.rs](https://github.com/vjeux/slean/blob/main/crates/slean-olean-abi/src/import.rs) (`build_maps`).
- Measurements, as reported in commits [248595dd6](https://github.com/vjeux/slean/commit/248595dd6) (region archives) and [f4857df98](https://github.com/vjeux/slean/commit/f4857df98) (uncounted entries).
