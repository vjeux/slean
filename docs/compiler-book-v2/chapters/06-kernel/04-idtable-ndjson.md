# Linear-probing hash-consing tables and NDJSON parsing

*Chapter 6, deep dive 4. Status: on. The tables serve every check of the evaluation-based kernel; the reader serves every `slean check` of an export.*

## Hash lookups in a Mathlib check

The evaluation-based kernel hash-conses everything it makes, as the second deep dive describes. Every new value and every new evaluation environment is first looked up, to return the existing copy if there is one.

On the arena's export of Mathlib, a check makes 378 M value lookups and 338 M evaluation-environment lookups. Of these, 137 M values and 114 M evaluation environments are new, so they are inserted after the lookup misses. The memo maps for evaluation, inference and definitional equality add about 200 M more lookups and inserts.

Before the check can start, the export reader must turn the file into a term store: about 107 M expressions, written one per line of JSON. Lookups and parsing are both small operations repeated hundreds of millions of times, so a few instructions each decide seconds.

## General-purpose hash maps

The default hash map in Rust, hashbrown, is a SwissTable. It keeps a control byte per slot holding seven bits of the hash, and compares a whole group of control bytes with the key's tag at once, 16 of them with SSE2. Candidates whose tag matches then have their keys compared in full.

slean's interning used such a table in a common pattern: a lookup, then on a miss an insert, which probes a second time. Whenever the table grows, a closure recomputes every entry's hash.

For hash-consing, the misses and the growth are the expensive part. The table holds only ids, so recomputing an entry's hash means reading the node the id names, and every growth of the table reads every node again. hashbrown's `entry` API, which finds and inserts in one probe sequence, measured 5% more instructions on the Mathlib export.

## `IdTable`: ids and 32-bit hashes in linear-probing slots

slean's `IdTable` is an open-addressing table with linear probing, built for this one access pattern. It holds a vector of slots, each a pair `[u32; 2]`, a mask and a count, and a lookup walks the slots:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/idtable.rs, IdTable::find
    pub(crate) fn find(&self, h32: u32, mut eq: impl FnMut(u32) -> bool) -> Option<u32> {
        let mut i = self.home(h32);
        loop {
            let [id1, h] = self.slots[i];
            if id1 == 0 {
                return None;
            }
            if h == h32 && eq(id1 - 1) {
                return Some(id1 - 1);
            }
            i = (i + 1) & self.mask;
        }
    }
```

A slot is 8 bytes: an id plus one, so that 0 can mean empty, and the id's 32-bit hash. The number of slots is a power of two, and the table is kept at most half full.

A probe starts at the key's *home* slot and walks forward until it finds the id or an empty slot. Each step is one load and two compares. The node behind an id is read only when the stored hash matches, which on a half-empty table is nearly always the right node.

The home slot comes from the high bits of a multiplication:

```rust
// slean (Rust): crates/slean-kernel/src/nbe/idtable.rs
    fn home(&self, h32: u32) -> usize {
        ((u64::from(h32).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize) & self.mask
    }
```

The high half of the product depends on all of the hash's bits, so similar hashes spread over the whole table. The constant is the 64-bit golden-ratio multiplier.

An insert reuses the hash its lookup computed, and walks to the first empty slot. Growing doubles the slots and moves every `[id + 1, hash]` pair to its new home using the stored hash, so no node is read and no hash is recomputed.

> **Figure 6.13 — Probing a linear-probing `IdTable`** *(interactive)*
>
> - **Concept:** a probe walks the run of occupied slots from the key's home and stops at the first empty slot. The table is a scaled-down model; real tables start larger.
> - **Initial state:** eight slots, `mask` = 7, holding four entries, the most a half-full table allows: id 3 (home 2) in slot 2, id 9 (home 2) in slot 3, id 4 (home 3) in slot 4, id 7 (home 6) in slot 6. Slots 0, 1, 5 and 7 are empty. Beside the table, a list of keys: ids 3, 9, 4, 7 and one absent key whose home is slot 2.
> - **Control:** clicking a key draws its probe path across the slots: grey for a hash mismatch, slate for the hit, rust for the empty slot that ends a miss.
> - **Caption:** A lookup for id 4 passes id 9 and stops at slot 4, and a miss stops at the first empty slot.
> - **By hand:** the absent key with home 2 visits slots 2, 3, 4 and 5: four probes.

> **Core invariant:** every entry lies in the run of occupied slots that begins at its home, because entries are never removed. A probe that meets an empty slot has seen every candidate.

Linear probing usually makes deletion awkward, and the table avoids the problem by not deleting. A session ends by emptying the table whole, back to room for one session's values, as the third deep dive describes.

### `MemoMap`

The memo maps follow the same design for results: a slot holds the key's 32-bit hash, the key and the value. The hash is forced odd with `| 1`, so 0 can mark an empty slot, and a probe compares the stored hash before the key.

The maps that use it are the evaluation memo, the two inference memos and the definitional-equality memos for successes and failures. The smaller maps, of constant types, unfoldings, recursor rules and universe substitutions, measured no better and stay hashbrown's.

| Change | Instructions | Peak memory |
|---|---|---|
| hashbrown → `IdTable` for values and evaluation environments | 471.22 G → 460.42 G (2.3% fewer) | 4.81–4.83 → 4.89–4.92 GB at 4 jobs |
| hashbrown → `MemoMap` for the memos | 460.42 G → 453.33 G (1.54% fewer) | 4.74 → 4.76 GB |

*Arena Mathlib export, release builds, instructions in user mode at 1 job, which is deterministic; reported on a shared 166-core Linux server. Peak memory as reported with each change; every run accepted the export's 721,845 declarations.*

The memory cost comes from the half-full rule. A table at most half full has at least two slots per entry, and for `IdTable` a slot is 8 bytes, so 16 bytes or more per entry. That is the price of probes that almost always end within a slot or two.

## The lean4export format

An export is a text file of JSON records, one per line. Here are lines from the export of the arena's test `eta-struct-major-and`, as Lean v4.36.0's exporter writes them:

```
-- lean4export output, abridged: slean crates/slean-kcheck/tests/data/eta-struct-major-and.ndjson
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},…}}
{"in":1,"str":{"pre":0,"str":"And"}}
{"in":2,"str":{"pre":0,"str":"a"}}
{"ie":0,"sort":0}
{"forallE":{"binderInfo":"default","body":0,"name":3,"type":0},"ie":1}
{"app":{"arg":5,"fn":4},"ie":6}
{"il":1,"param":8}
```

Each line defines one object and refers only to objects defined on earlier lines. `in` numbers a name, `il` a universe level and `ie` an expression. Declarations come as records of their own, such as `{"axiom":{…}}` or `{"thm":{…}}`, which name their type and value by expression ids.

Three properties of the exporter's output make a fast reader possible:

1. The JSON is canonical: keys sorted, no whitespace. A record of a given kind has exactly one layout.
2. Expression ids are dense, starting at 0 and ascending in file order, with no duplicates.
3. Applications dominate: nine lines in ten are `app` records.

## A byte-pattern fast path

Because each kind has one layout, the reader does not need a JSON parser for most lines. It matches the bytes against the expected layout, reading only the numbers:

```rust
// slean (Rust): crates/slean-ndjson/src/fast.rs, abridged
pub fn app_line(buf: &[u8]) -> Option<(u64, u64, u64, usize)> {
    …
    c.lit(b"{\"app\":{\"arg\":")?;
    let a = c.num()?;
    c.lit(b",\"fn\":")?;
    let f = c.num()?;
    c.lit(b"},\"ie\":")?;
    let id = c.num()?;
    c.lit(b"}")?;
    c.done()?;
    Some((id, f, a, c.i))
}
```

Each `lit` compares a fixed byte string as a fixed-size array. Any deviation, such as an escape in a string, a declaration record or an unusual number, makes the fast path return `None`, and the line goes to the general parser.

The reader tries `app_line` first for every line. Placing an application costs no dispatch on the record kind and no intermediate record: the three numbers go straight into the store as a node at the expression's id. Other common lines, for names, levels and expressions, are parsed into `FastRec`, a compact record that holds no heap data.

> **Core invariant:** the fast path and the general parser give the same record for every line the fast path accepts. The specification requires this of the codec, which slean's `leanexport` also writes with.

### SWAR parsing of eight digits

Most of a line is numbers, so the fast path reads a number eight bytes at a time. The technique is *SWAR*, SIMD within a register: one 64-bit load holds eight digits, and ordinary arithmetic processes all of them at once.

```rust
// slean (Rust): crates/slean-ndjson/src/fast.rs, C::num, abridged (comment omitted)
            let w = u64::from_le_bytes(b.try_into().expect("8 bytes"));
            let x = w ^ 0x3030_3030_3030_3030;
            let t = (x.wrapping_add(0x7676_7676_7676_7676) | x) & 0x8080_8080_8080_8080;
            let n = (t.trailing_zeros() / 8) as usize;
            …
            let mut v = x << (8 * (8 - n));
            v = (v.wrapping_mul(10).wrapping_add(v >> 8)) & 0x00ff_00ff_00ff_00ff;
            v = (v.wrapping_mul(100).wrapping_add(v >> 16)) & 0x0000_ffff_0000_ffff;
            v = (v.wrapping_mul(10000).wrapping_add(v >> 32)) & 0x0000_0000_ffff_ffff;
```

The steps, for the bytes `12345678`:

1. XOR with `0x30` in every byte turns the ASCII digits into the values 1 to 8, one per byte.
2. Adding `0x76` to each byte, and OR-ing in the byte itself, sets the high bit of the first byte that is not a digit. A carry can disturb the bytes after it, which does not matter: `n` counts only the digit bytes before the first set bit, here all 8.
3. Shifting the `n` digits to the top of the word fills the bottom with zero bytes, which act as leading zeros.
4. Three multiply-and-add steps merge neighbours: bytes into pairs, pairs into groups of four, groups into one number.

> **Figure 6.14 — Parsing `12345678` with three multiplications** *(static)*
>
> - **Concept:** each step merges adjacent lanes, doubling their width.
> - **Content:** four rows of lanes. Row 1: eight byte lanes `1 2 3 4 5 6 7 8`. Row 2, after `× 10 + (v >> 8)` and the mask: four 16-bit lanes `12 34 56 78`. Row 3, after `× 100 + (v >> 16)`: two 32-bit lanes `1234 5678`. Row 4, after `× 10000 + (v >> 32)`: one lane `12345678`. Arrows show which lanes each step combines.
> - **Caption:** Eight digits become one number in three steps instead of eight.
> - **By hand:** 1234 × 10000 + 5678 = 12,345,678.

A number longer than eight digits continues one digit at a time after the first eight, up to 19 digits, a length that always fits in a `u64`. A longer number, even a 20-digit one that would fit, goes to the general parser, and so do leading zeros, which canonical JSON forbids.

## The chunked read pipeline

Parsing is only one of the jobs of the reader. Names and levels must be interned in file order, export ids must be translated into store ids, and every expression node needs its cached hash, range, flags and support computed from its children's.

The reader splits the file into chunks of the file's size divided by sixteen times the thread count, clamped to between 1 MiB and 16 MiB, and runs the jobs as a pipeline:

1. **Parsers**, one per thread, parse chunks in any order. The fast path writes each expression straight into the store at its export id, inside one contiguous block reserved for all expressions.
2. **The records thread** interns names, levels and declarations in file order, chunk by chunk.
3. **Two fixers** translate a chunk's references to names, levels and literals into store ids, once the records thread has interned every chunk up to that one.
4. **A publisher** releases fixed chunks in order, and **up to eight builders** compute the cached data, first for nodes whose children are ready, then the rest once earlier chunks are built.
5. **The expression index**, which hash-consing lookups need, is built last, and `slean check` defers it to run beside the kernel workers.

> **Figure 6.15 — The export reader's pipeline** *(static)*
>
> - **Concept:** parsing, interning, fixing and building overlap, so later chunks are parsed while earlier ones are finished.
> - **Content:** five lanes left to right: parser threads (several chunks in flight), the records thread (one chunk at a time, in order), two fixers, the publisher, and up to eight builders. Chunk boxes `k`, `k+1`, `k+2` sit in different lanes at once. An arrow from the records thread back to the parsers is labelled "parsers intern names while the records thread lags two rounds of chunks". The index sits at the end, beside the kernel workers.
> - **Caption:** Every stage works on a different chunk at the same moment.
> - **By hand:** a 4 GiB file read on 4 threads gets chunks of 4 GiB / 64 = 64 MiB, clamped to 16 MiB: 256 chunks.

The pipeline keeps one thread from becoming the bottleneck. The records thread was busy for the whole parse, so parsers intern names themselves while it lags two rounds of chunks behind. Names are hash-consed, so each name is stored once whichever thread interns it, although the ids names receive can differ from run to run.

The index is the last step, and only the reference checker uses it. Building it beside the kernel workers lets them start sooner, and building it in two groups of shards, reusing one buffer, keeps its temporary memory from adding to the check's peak.

Each parser also keeps its read buffer from one chunk to the next and zeroes it only where it grows. A comment in the reader records why: zeroing 16 MB a chunk was 5% of a read's fills from main memory.

> **Core invariant:** expressions do not depend on the thread count. Every expression keeps its export id and its content, whatever the chunk boundaries and the interleaving.

Names, levels and literals can receive different ids in different runs. The reader's digest, `slean check --digest`, therefore folds every expression's kind, children, cached data and content hash into 64 bits, with names and literals entering through content hashes. Equal digests are strong evidence of the same store, not a byte-for-byte comparison.

The specification and the change records give these effects:

| Change | Effect |
|---|---|
| overlapping parsing, interning, fixing and building | read 2.7 s instead of 4.8 s |
| parsers interning names while the records thread lags | read 2.07 s instead of 2.5 s at 4 jobs; 1.7 s instead of 2.1 s at 8 jobs |
| application lines straight from the buffer to the store | whole check 483.53 G → 480.06 G instructions (0.72% fewer) at 1 job |
| deferred index built in two groups of shards | peak memory 5.76 → 4.81 GB; wall time unchanged; 0.9% more instructions |

*Arena Mathlib export, as reported in slean's fast-kernel specification and change records; the third row measured on a shared 166-core Linux server, the fourth at 4 jobs over six alternating rounds.*

## Limits of the reader and the tables

- **The fast path needs the exporter's shape.** Expression ids must be dense from 0, ascending, without duplicates. A file with any other numbering goes to the general reader, which parses and checks it.
- **Metadata is dropped.** The kernel ignores `mdata` annotations, so the reader drops them, and an expression shares its id with its annotated form.
- **The index cannot be skipped.** A design without it cuts the Mathlib peak from 4.81 GB to 3.63 GB but gives wrong rejections. The reference checker compares its well-known constants by id, which is right only while every term it builds is looked up in the store.
- **Tables never shrink mid-session.** An `IdTable` or `MemoMap` grows by doubling and is emptied only when a session starts, so one large declaration keeps its tables until then.

## Sources

- slean:
  - [crates/slean-kernel/src/nbe/idtable.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/idtable.rs): `IdTable`.
  - [crates/slean-kernel/src/nbe/memomap.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/memomap.rs): `MemoMap`.
  - [crates/slean-kernel/src/nbe/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/mod.rs): `intern`, `push` and the session's table sizes.
  - [crates/slean-ndjson/src/fast.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ndjson/src/fast.rs): `app_line`, `C::lit` and `C::num`.
  - [crates/slean-ndjson/src/parse.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ndjson/src/parse.rs): `FastRec`.
  - [crates/slean-export/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-export/src/lib.rs): chunking, `ReadBuf`, `place_app` and the read pipeline.
  - [crates/slean-term/src/bulk.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/bulk.rs): building cached data in ranges, and the deferred index.
  - [crates/slean-kcheck/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kcheck/src/lib.rs): `store_digest` and the deferred index beside the check.
  - [crates/slean-kcheck/tests/data/eta-struct-major-and.ndjson](https://github.com/vjeux/slean/blob/main/crates/slean-kcheck/tests/data/eta-struct-major-and.ndjson): the export lines quoted above.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): the store's independence from threads, one codec, the overlapped read and the deferred index, with their measurements.
  - [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): the prototype without an index.
  - Change records: [686c69d5e](https://github.com/vjeux/slean/commit/686c69d5e) (`IdTable`), [2d223f4b0](https://github.com/vjeux/slean/commit/2d223f4b0) (`MemoMap`) and [addceaa1c](https://github.com/vjeux/slean/commit/addceaa1c) (application lines).
- Projects:
  - [leanprover/lean4export](https://github.com/leanprover/lean4export): the export format.
  - [rust-lang/hashbrown](https://github.com/rust-lang/hashbrown): the SwissTable hash map.
