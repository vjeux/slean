# The value store

*Chapter 8, deep dive 2. Status: on wherever slean writes a `.slean` file: the Lean core a release may ship as one store, prebuilt downloads and databases. Every module file of a store is re-created from it byte for byte.*

## A closure of modules as one object graph

Region files are fast to map and poor to ship. The closure of `import Mathlib` is 55,625 region files, 7.86 GB, full of absolute addresses that differ from file to file and of objects repeated across files: the same names, the same universe levels, the same subterms. A compressor finds repeated byte sequences, but it cannot tell that two objects stored at different addresses in different files are the same object.

The *value store* is slean's answer. Its input is a closure of modules, a set closed under imports, as their region files. Its output is one pointer-free, hash-consed object graph in three columns, from which every module file can be re-created exactly. A reader decodes it with checks on every reference and recomputed field, and no stored address is ever followed.

## Objects in first-occurrence order

The encoder visits the modules in closure order, imports first, and each part's objects in file order, which is children first. It numbers each distinct object the first time it meets it. Every object's children therefore have smaller numbers than the object itself, as in the region files, so a decoder can rebuild objects in number order.

Objects are *hash-consed* by content: identical objects anywhere in the closure are stored once. That loses nothing a file holds, because Lean's compactor merges equal constructors, arrays, strings and the like within a file in the same way (the backbone's fourth property). Re-compacting a module's parts from the shared graph therefore gives back the file's exact bytes.

Big numbers are the exception. Lean's compactor never merges two distinct big numbers with equal values, so a store that merged them would re-create files with one copy where the original had two. The encoder keys each big number by its module, part and address, and so stores every copy.

## Three columns

Each distinct object is written once, in three columns:

- **lens:** per object, the length of its body, shifted left by five bits, and in those five bits the *formula* of a cached field left out of the body, or 0;
- **bodies:** what the object's layout does not imply: a constructor's tag, field count and scalars; an array's length; a string's bytes; a big number's sign and limbs;
- **refs:** the object's children in order, each either an immediate, stored as its word, or another object.

Besides the three columns, a module table gives each module's name, the header fields of its parts and the number of each part's root. With it, a decoder can produce any module's files once it has decoded the objects up to that module.

> **Figure 8.6 — The `Nat.add` region as value-store rows** *(static)*
>
> - **Concept:** the 144 bytes of objects in the backbone's region become four rows of lengths, bodies and references, with both hashes left out.
> - **Content:** four rows numbered 0 to 3: the string `"Nat"`, the name `Nat`, the string `"add"`, the name `Nat.add`. Columns: the length and formula; the body (tag 249 then `Nat`; tag 1 and 2 fields; tag 249 then `add`; tag 1 and 2 fields); the references (none; the immediate `0x1` and object 0; none; objects 1 and 2). The two hash fields are drawn struck out, with "recomputed" beside them.
> - **Caption:** A body keeps only what the layout cannot predict, and a hash is recomputed from the children.
> - **By hand:** the region's objects take 40 + 32 + 40 + 32 = 144 bytes. The bodies take 4 + 2 + 4 + 2 = 12 bytes: a tag and three bytes for each string, a tag and a field count for each name. The two hashes, 2 × 8 = 16 bytes, are recomputed. The references are 1 immediate and 3 objects.

## Fields that can be recomputed

Several kinds of Lean objects cache a value computed from their children. A `Name.str` caches its hash, and a `Level` and an `Expr` cache a 64-bit data word; an expression's word packs a hash, a depth, flags and a range of loose bound variables (Chapter 4). Those words are the least compressible part of a term, since a hash looks random.

So when the encoder meets such a field, it tries Lean's own formulas on the object's children. If one gives back the stored value, it leaves the field out and records the formula's code in the lens column:

```rust
// slean (Rust): crates/slean-db/src/values.rs, normalize, constructors, abridged
            let s = o.scalars();
            body.push(fields.len() as u8);
            let mut from = 0;
            if s.len() >= 8 {
                let w = u64::from_le_bytes(s[..8].try_into().unwrap());
                if let Some(&c) = formulas(o.tag(), fields.len(), s.len())
                    .iter()
                    .find(|&&c| derive(objs, c, &fields) == Some(w))
                {
                    code = c;
                    from = 8;
                }
            }
            body.extend_from_slice(&s[from..]);
```

The decoder has no original to compare a left-out field with. It recomputes the field from the object's children with the recorded formula, and refuses the store when that formula cannot be evaluated on them. A field that no formula reproduced at encoding time stays in the body, so the encoding remains exact for objects built some other way.

> **Core invariant:** re-compacting a module's parts from a decoded store gives the bytes of the region files the store was built from: the store keeps everything Lean's formulas cannot recompute, and recomputes the rest with those formulas.

## References coded by prediction

References dominate. Once the lens and bodies columns are compressed, references take 89–90% of a store: 108 of 121 MB for Lean's core. Most of their bits go to references back to objects referenced before, 79% of them on `Init`'s closure, at 11.2 bits each when coded as plain recency ranks.

The encoder therefore codes each object reference by what predicts it best, trying four predictions in order:

1. **A sibling hit:** the target that followed the same previous sibling, in the same field of the same tag, the last time; one flag, coded only when such a prediction exists.
2. **A cache hit:** one of the eight targets last referenced from the same tag and field, by its index in that context's move-to-front cache.
3. **A fresh object:** one made in the current block and not referenced yet, by how many such objects were made after it. Objects are mostly made just before their first parent, so these numbers are small.
4. **A rank:** otherwise, the target's move-to-front rank over every object, the number of distinct objects made or referenced since it was last used.

Every number is then coded by a binary range coder whose probabilities depend on the context: the referencing object's kind and field, and for ranks and places the size class of the previous one. Probabilities are 16-bit and adapt fast at first, by 1/2, 1/3 and so on, then by 1/32 per bit.

The coder works in blocks of 2²⁰ objects. Each block's models, caches, sibling table and fresh objects start afresh, so the reference streams of different blocks decode in parallel, none of them reading another's. The objects themselves still refer to objects of earlier blocks, or of a base store. The sibling table is a hash map that is only looked up and written, never iterated, so the store does not depend on its iteration order.

| References column | Recency ranks | Predictions | Change |
|---|---|---|---|
| Lean core (`Init`, `Std`, `Lean`, `Lake`) | 108.3 MB | 94.0 MB | −13.2% |
| Mathlib, as a delta over the core | 271.3 MB | 242.3 MB | −10.7% |

*From slean's change record, on these two stores; the hydrated files were identical under both layouts. Decoding the core took 5% more CPU time with predictions.*

## Re-creating the files

Decoding rebuilds every object in number order and recomputes the left-out fields. It refuses a store that is truncated, refers to an object out of range, or holds a field whose formula cannot be evaluated. Re-compacting each module's parts from the decoded objects with slean's port of Lean's compactor then gives the files. In the change record that introduced the brotli columns, hydrating Lean's core from its store wrote 12,770 files in 5.5 s, 3.0 s to decode and 2.4 s to write, each byte-identical to the original.

Hydration takes one of two forms. Eager hydration decodes the whole store into a temporary directory, marks it complete and renames it into place, so that a reader never sees a partial copy.

Lazy hydration serves `lean` when a database names a store. The search path gets one more directory, after every other entry, so that it serves only modules found nowhere else. Unless a complete copy is already there, nothing is decoded at first: only the store's package directories are made. Each module's files are written when the module is first imported, by a decoder that keeps its position and decodes the store only as far as that module needs.

Each hydrated file is recorded as validated as soon as it is in place, since the compactor wrote it from decoded objects. A later process with the same record maps it without a walk, as the first deep dive describes.

## Delta stores

A project's store is mostly its dependencies, so a store can be written against a *base* store. The base's objects keep their numbers; only objects after them are written, in blocks of their own, with the module table of the project's modules. A module whose files are byte-identical to one of the base's points at the base's entry.

A delta decodes only over its base. It names the base's store id and object count, and a decoder given a different base, or none, refuses it.

> **Figure 8.7 — Mathlib as a delta over Lean's core** *(static)*
>
> - **Concept:** a delta store numbers its objects after the base's, so it holds only what the base lacks.
> - **Content:** one long bar of object numbers. The first segment, in grey, is the core's 38,750,305 objects in 37 blocks; the second, in slate, Mathlib's 124,487,861 new objects in 119 blocks. Above the bar, the files each part re-creates: the core's 12,770 parts from the grey segment; Mathlib's 55,625 parts from both.
> - **Caption:** Mathlib's store holds only the objects Lean's core does not already have.
> - **By hand:** 38,750,305 / 2²⁰ ≈ 36.96, so 37 blocks; 124,487,861 / 2²⁰ ≈ 118.7, so 119 blocks; 38,750,305 + 124,487,861 = 163,238,166 objects in all.

Measured on Mathlib v4.36.0 in the change record that introduced delta stores, the delta over the core re-created all 55,625 parts, 7.86 GB, identical to the files. Encoding took 93 s and decoding over the base 10.8 s, with a peak of 42.7 GB. A small closure shows the same economy: `Init.Core` over `Init.Prelude`'s store adds 240,872 objects in 0.93 MB.

## Compressing the columns

The lens, bodies and module columns are stored under brotli at its highest quality, in independent chunks of at most 8 MiB that compress and decompress in parallel. The references column stays raw, since range coding has already removed what brotli could find. The store id hashes the raw columns, so compression settings do not change it.

| Column of Mathlib's whole store | Raw | brotli, quality 11 |
|---|---|---|
| lens | 180.6 MB | 13.4 MB |
| bodies | 528.6 MB | 28.9 MB |
| module table | 2.0 MB | 0.4 MB |

*From slean's change record, on Mathlib v4.36.0's store; a 30-core machine encoded the lens column in 26 s and the bodies in 62 s at this quality.*

The pure-Rust zstd encoder slean used before, which implements only zstd's fastest setting, left about a quarter of a delta store on the table. With brotli, Lean's core went from 157.2 MB to 121.0 MB, and predicted references then brought it to 106.7 MB.

## Determinism and three identities

The same closure, in the same order, gives the same store byte for byte, however many threads encoded it. Three different hashes name what a store holds:

1. **A module id**, 16 bytes of BLAKE3 over the module's parts: for each part of its data chain and then of its IR chain, the part's chain, its place and its length, then its bytes. It is the same in every store that holds the module, and the region cache of the next deep dive files modules by it.
2. **A store id**, 16 bytes of BLAKE3 over the object count, the block size, the base's id and count for a delta, then the module table and the three columns, each with its length. It names a store whatever its columns' compression, and hydrated directories are named by it.
3. **An asset digest**, the full 32-byte BLAKE3 hash of a whole `.slean` file, by which the CDN of the fourth deep dive names its downloads.

A hash identifies bytes only relative to a name that comes from somewhere trusted, such as an index the reader already checked. It does not say who produced the bytes, or prove anything the modules assert.

## Limits of the value store

- **Decoding has a cost.** A store is compact on disk, but a process that reads it decodes objects: 3.0 s for Lean's core in the measurement above. The region cache of the next deep dive keeps the result for later processes of the same user.
- **Encoding needs the whole closure.** Mathlib's delta needed 42.7 GB at its peak, so stores are built on large machines and shipped, not built on every laptop.
- **A delta needs its exact base.** A store over another core, even one differing by a single object, is refused rather than patched.
- **Big numbers are stored once per copy.** Exactness to the file forbids merging them.

## Sources

- slean:
  - [crates/slean-db/src/values.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/values.rs): numbering, hash-consing, the three columns, recomputed fields, hydration, delta stores, module ids and store ids.
  - [crates/slean-db/src/refcode.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/refcode.rs): references coded by prediction and range coding.
  - [crates/slean-db/src/format.rs](https://github.com/vjeux/slean/blob/main/crates/slean-db/src/format.rs): sections and their codecs.
  - [specs/018-database/spec.md](https://github.com/vjeux/slean/blob/main/specs/018-database/spec.md): the value store, section codecs, hydration and delta stores.
  - [specs/035-release-packaging/spec.md](https://github.com/vjeux/slean/blob/main/specs/035-release-packaging/spec.md): Lean's core shipped as a store.
  - Change records: [5e95bd20e](https://github.com/vjeux/slean/commit/5e95bd20e) (brotli columns, with the column and store sizes and the core's hydration time), [113b43d17](https://github.com/vjeux/slean/commit/113b43d17) (references coded by prediction) and [aa3dfa25c](https://github.com/vjeux/slean/commit/aa3dfa25c) (delta stores, with the Mathlib measurements).
- Lean 4 v4.36.0:
  - [src/runtime/compact.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/compact.cpp): the compactor whose merging the store reproduces, and its treatment of big numbers.
  - [src/Lean/Expr.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean) and [src/Lean/Level.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Level.lean): the cached data words of expressions and levels.
- Projects:
  - [google/brotli](https://github.com/google/brotli): the column compressor.
  - [BLAKE3-team/BLAKE3](https://github.com/BLAKE3-team/BLAKE3): module ids, store ids and asset digests.
