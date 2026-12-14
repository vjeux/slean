# Hash-consed expression nodes and support masks

*Chapter 6, deep dive 1. Status: on. Every slean term store uses this layout, and the evaluation-based kernel reads it.*

## Memory reads in the evaluation-based kernel

The evaluation-based kernel from the backbone of this chapter visits terms all the time. To evaluate a term, infer its type or decide whether a closure needs a variable, it first reads the term's node from the store.

The arena's export of Mathlib holds about 107 million expressions. As one uniform array of 24-byte nodes, that is 107 M × 24 B ≈ 2.57 GB, far more than any cache holds, so many node reads go to main memory.

The comparison with Gruszka, one of the fastest kernels in the arena, shows where the time goes. On the Mathlib export at 4 jobs, with both checkers built with profile-guided optimization for the native CPU and run on one AMD EPYC Genoa machine, the two finish in about the same wall time: 23.75 s for slean, 23.92 s for Gruszka.

slean gets there with fewer instructions, 438.4 G against 448.1 G, but more cycles, 294 G against 259.2 G. Its run fills 799 M cache lines from main memory, against 487 M for Gruszka's kernel alone: about 1.6 times as many. It also peaks at 4.87 GB of memory, against 1.97 GB.

So the size of a node is a performance decision: a smaller node puts more of the store in every cache line and every page.

## Lean's `Expr` object

Stock Lean stores an expression as an ordinary Lean object (Chapter 1). An application `f a` is the constructor `Expr.app` with two object fields, the pointers to `f` and to `a`, and one 8-byte scalar field, the cached `Expr.Data`.

On a 64-bit build that is 8 + 16 + 8 = 32 bytes, as Lean v4.36.0's `lean.h` lays it out. `Expr.Data` packs a 32-bit hash, an 8-bit approximate depth, four flags and a 20-bit loose bound variable range.

Two equal expressions may or may not be the same object. Lean shares subterms where the code that built them did, and its kernel compares terms structurally with `expr_eq_fn`, which walks both terms and caches pairs of shared nodes it has already compared.

## The 24-byte `ExprNode`

slean's term store, the crate `slean-term`, keeps expressions as plain records in arrays, addressed by 32-bit ids:

```rust
// slean (Rust): crates/slean-term/src/node.rs, abridged (attributes and doc comments omitted)
#[repr(C)]
pub struct ExprNode {
    pub(crate) kind: ExprKind,
    pub(crate) bits: u8,
    pub(crate) lbr: u16,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) c: u32,
    pub(crate) d: u32,
    pub(crate) hf: u32,
}
```

`kind` is the constructor and `bits` holds small flags such as binder information. `lbr` is the loose bound variable range, `d` the support mask described below, and `hf` the hash and flags. The four 32-bit fields `a` to `d` hold children and payloads by kind. For an application, `a` is the function's id and `b` the argument's. For a binder, `a` is the name, `b` the binder type and `c` the body. A small natural-number literal keeps its 64-bit value in `a` and `b`.

Here is the term `Nat.succ #0` in both representations, on a 64-bit little-endian build:

```
-- Layout of Nat.succ #0, from Lean v4.36.0 src/include/lean/lean.h and slean crates/slean-term/src/node.rs
Lean v4.36.0: Expr.app object (32 bytes)        slean: ExprNode (24 bytes)
+0   header (m_rc, m_cs_sz, m_other, m_tag)    +0   06        kind = App
+8   pointer to Expr.const Nat.succ []         +1   00        bits
+16  pointer to Expr.bvar 0                    +2   01 00     lbr = 1
+24  Expr.Data: hash (32 bits), depth = 1,     +4   a         id of the node `Nat.succ`
     flags = 0000, range = 1                   +8   b         id of the node `#0`
                                               +12  c = 0     unused by App
                                               +16  d = 1     support mask: #0 is read
                                               +20  hf        28 hash bits, flags 0000
```

The ids in `a` and `b` depend on the store the term was built in. Everything else is a function of the term's content.

> **Figure 6.5 — `Nat.succ #0` as Lean's `Expr.app` and as slean's `ExprNode`** *(static)*
>
> - **Concept:** the same application in 32 and in 24 bytes, field by field.
> - **Content:** two horizontal byte strips on one scale. Lean's: header (8), function pointer (8), argument pointer (8), `Expr.Data` (8) subdivided into hash 32, depth 8, flags 4, range 20 bits. slean's: `kind` 1, `bits` 1, `lbr` 2, `a` 4, `b` 4, `c` 4, `d` 4, `hf` 4 with its 28 hash bits and 4 flag bits marked. Values for `Nat.succ #0` written in each cell; the 8 bytes of difference shaded at the right end of Lean's strip.
> - **Caption:** The node drops the object header and replaces two 8-byte pointers with 4-byte ids.
> - **By hand:** 32 − 24 = 8 bytes for this application; two uniform arrays of 107 M records that differ by 8 bytes a record differ by about 0.86 GB.

The two layouts make different trade-offs. Lean's object has a reference count, so it can be freed and updated in place. slean's node has none: a store only grows, and it is dropped as a whole. The node needs no pointers either, because every child is an index into the same arrays.

## Ids, hash-consing and the local overlay

Every interned object of a store gets a 32-bit id: names, strings, universe levels, level lists, expressions, big numbers, metadata maps and syntax trees each have their own id space. The id is an index into the kind's array.

The store's arrays grow in chunks of 65,536 entries that never move, so a node can be written by one thread while others read different nodes. The ids below 2³¹ are the store's own. The top bit, `LOCAL_BIT`, marks the ids of a per-worker overlay, described below.

The store *hash-conses*: it never holds two equal nodes. Interning a new node follows four steps:

1. Build the node from its view and compute its cached data: hash, range, flags and support.
2. Pick one of 256 *shards* of the index from bits 32–39 of the hash, and lock it.
3. Look the hash up in that shard; for each candidate, compare the fields with `same`.
4. If nothing matches, take the next id from the thread's reserved block of 1,024 expression ids, write the node there, and insert the id. Each kind reserves blocks of its own size.

> **Figure 6.6 — Interning `Nat.succ #0` from two threads** *(static)*
>
> - **Concept:** two builders that intern the same term get the same id, through one shard of the index.
> - **Content:** two builder threads, each holding a block of reserved expression ids (`[4096, 5120)` and `[5120, 6144)`, illustrative). Both build the node of `Nat.succ #0`, both compute the same hash, both select shard `(hash >> 32) & 255`. The first finds nothing and writes id 4096; the second finds 4096 and writes nothing. The 256 shards are drawn as a row of locks, one highlighted.
> - **Caption:** Equal terms meet in the same shard, so a store holds each term once.
> - **By hand:** a hash whose bits 32–39 are `0x2a` goes to shard 42.

The comparison in step 3 is cheap because children are already ids. Two applications are the same node exactly when their function ids and argument ids are equal: hash-consing works bottom-up, one node at a time.

> **Core invariant:** within one store and one worker's overlay, two equal ids denote structurally identical terms, and two structurally identical terms get the same id, free variables excepted. Ids from different stores or overlays are not comparable.

Free variables are the exception because their meaning is chosen by whoever creates them, so the store does not merge them.

The structural hash is computed from content, never from ids, so the same term has the same hash in every store and every process. Like Lean's `Expr.hash`, it ignores binder names and binder information.

Two terms that differ only in a binder's name therefore hash alike, but they remain different nodes: `same` compares the binder name's id too. Hash-consing is structural, not alpha-equivalence: `fun x => x` and `fun y => y` get different ids, and definitional equality treats them as equal anyway.

Once the store is complete, `Store::freeze` turns it into a `Frozen` store whose lookups take no locks. Each kernel worker then interns the terms it builds into a `Local` overlay.

An overlay first looks a new node up in the frozen base, when all of the node's children are base ids. Only a node that the base lacks gets a local id, with the top bit set. This keeps every term that exists in the store at its store id, so the invariant above holds across the base and the overlay.

Ids are reserved in blocks, so some ids below a store's count may never be written. Freezing allocates the chunks such ids fall in, zeroed. A zeroed node has the kind `Hole`, and reading a frozen store never touches unallocated memory.

## A loose bound variable range in 16 bits

Lean's `Expr.Data` keeps the range in 20 bits and panics with "too many bound variables" above 1,048,575. slean's node keeps it in 16 bits and saturates instead. `lbr_of` caps a computed range at `LBR_MANY`, and a binder's body keeps a saturated range:

```rust
// slean (Rust): crates/slean-term/src/node.rs, abridged
fn lbr_under(k: u16) -> u16 {
    if k == LBR_MANY {
        k
    } else {
        k.saturating_sub(1)
    }
}
```

`LBR_MANY` is 65,535, and `loose_bvar_range` reads it as `u32::MAX`, an upper bound. A binder normally lowers the range of its body by one, because the binder captures the innermost variable. A range saturates when it reaches 65,535, that is, when a term uses the index `#65534` or a higher one, and from then on every term built over it stays saturated.

The consequence reaches the kernel. A saturated term might be closed, and its node cannot say so. The kernel therefore *declines* a declaration whose type or value has a saturated range, with the message that a term "is nested under 65,535 binders or more". A long chain of binders whose variables are never used saturates nothing: only the reach of the loose indices counts. A decline is not a verdict, so this limit never turns a valid declaration into a rejection.

## 28 hash bits and four flags in one word

The last word of the node, `hf`, holds two things. Its low 28 bits are taken from the 64-bit structural hash, and its high 4 bits are the flags `HAS_FVAR`, `HAS_EXPR_MVAR`, `HAS_LEVEL_MVAR` and `HAS_LEVEL_PARAM`:

```rust
// slean (Rust): crates/slean-term/src/node.rs, abridged
fn pack_hf(h: u64, flags: u8) -> u32 {
    let h32 = (h ^ (h >> 32)) as u32;
    (h32 & ((1 << HASH_BITS) - 1)) | (u32::from(flags) << HASH_BITS)
}
```

Folding the high half of the hash into the low half before truncating keeps entropy from all 64 bits. `ExprNode::hash` multiplies the 28 kept bits by the constant `0x9e3779b97f4a7c15` to spread them over 64 bits again, because hash tables take buckets from the low bits and tags from the high ones.

Twenty-eight bits distinguish about 268 million values. That only affects how often two different nodes share a hash, and every lookup compares the fields with `same` after the hash matches. A collision costs a comparison, never a wrong answer.

## The support mask in the fourth field

The evaluation-based kernel asks one question about terms more than any other: which loose bound variables does this term read? The answer decides how much of an evaluation environment a closure keeps, whether an argument needs to be evaluated at all, and which arguments of two applications of the same definition must be compared.

Only a `let` node uses all four fields: name, type, value and body. Every other kind leaves `d` free, so the node stores the answer there. The *support mask* has bit `i` set when the variable `#i` occurs in the term.

> **Figure 6.7 — The support mask of `f #0 #2 #5` under binders** *(interactive)*
>
> - **Concept:** a binder removes its own variable from the mask and shifts every other bit down by one.
> - **Initial state:** the term `f #0 #2 #5` with no binder around it; a row of 32 bit cells for the mask with bits 0, 2 and 5 set (`0b100101` = 37), and the range 6 beside it.
> - **Control:** one slider, the number of binders `k` wrapped around the term, from 0 to 6. Each step drops bit 0 off the right end and slides the remaining bits one cell right; the variables in the term are relabelled to match.
> - **Caption:** Under six binders, the term is closed and its mask is zero.
> - **By hand:** under one binder the mask is 37 >> 1 = 18 (`0b10010`), the variables `#1` and `#4`.

The node computes the mask from its children's, like the range and the flags. An application takes the union of its two children's masks. A binder takes its type's mask and adds its body's mask shifted right by one:

```rust
// slean (Rust): crates/slean-term/src/node.rs, abridged (doc comments omitted)
fn support_of(n: &ExprNode) -> u32 {
    if n.lbr == 0 {
        0
    } else if n.kind == ExprKind::Let {
        SUPPORT_NONE
    } else {
        n.d
    }
}
…
fn support_under(x: u32) -> u32 {
    if x == SUPPORT_NONE { x } else { x >> 1 }
}
```

A mask is kept only when it can be exact. A closed term always keeps the empty mask, 0. An open term keeps its mask when its range is at most 31 and no open `let` or term of a larger range sits inside it.

Otherwise the node stores `SUPPORT_NONE`, which is `u32::MAX`. That value is a sentinel, not a set of variables: a term of range at most 31 reads only `#0` to `#30`, so bit 31 is never set in a kept mask.

Ranges 0 and 1 need no mask at all: the support is empty, or `#0` alone, even for a `let`. For a larger range without a kept mask, the kernel computes the answer itself, up to range 63, and memoizes it per worker. Above range 63 it reports the support as unknown, and the kernel then keeps whole evaluation environments. Unknown costs sharing, never correctness.

> **Core invariant:** a kept mask is exact. It contains every loose variable the term reads, and no other.

The direction of an error matters. An extra bit would only make a closure keep a value it never reads: sound, but sharing less. A missing bit would let the kernel replace a slot the term does read with a placeholder, and evaluation would then compute with the wrong value. A kernel that computes with wrong values can accept a false theorem.

## Alternatives to the 24-byte layout

The specification measured or ruled out three alternatives to this layout:

- **A 32-byte node.** A node that keeps a 32-bit range, a separate flags byte and the whole 64-bit hash, aligned to 8 bytes, takes 32 bytes. The first row of the table below measures what those 8 extra bytes cost.
- **A 16-byte node.** The specification notes that a 16-byte node would also have to move `let`'s fourth field and the hash out of the node. That means a side table for `let` bodies and a separate read for every hash comparison.
- **A shared support table.** A table of 8 bytes per expression, written on every page up front, takes 0.86 GB for the Mathlib export's 107 M expressions. With masks in the nodes, only 1.3% of support queries get past the node, so each worker memoizes those few answers in a small hash map instead.

Each step was measured on the arena's Mathlib export:

| Change | Instructions | Cycles | Peak memory |
|---|---|---|---|
| 24-byte nodes instead of 32-byte | +0.5% | about 2% fewer; lower in 5 of 6 rounds | 7.58 → 6.57 GB |
| support mask kept in the node | 1.0% fewer | lower in every round; median −13.9 G, about 4% | not reported |
| per-worker memos instead of a shared support table | +0.15% | within noise (median +2.7 G) | 6.52 → 5.82 GB (medians) |

*Arena Mathlib export, `slean check` at 4 jobs, as reported in slean's fast-kernel specification; cycle figures from six rounds in alternating order.*

Measurement order matters for changes this small. Runs that always put the 24-byte layout second showed 2.5% fewer cycles and 2.6% less time; alternating the order gives the figures in the table. A change that always runs second is favoured, so the specification requires alternating rounds.

## Limits of the layout

- **2³¹ ids per kind and store.** An id is 32 bits, and the top bit marks overlay ids. A store that would pass 2³¹ expressions stops with "slean-term store is full".
- **Saturated ranges.** A declaration whose type or value has a saturated range is declined, not checked.
- **Range 63 for supports.** Above it, the kernel treats the support as unknown and keeps whole evaluation environments, which loses sharing.
- **`let` keeps no mask.** A `let` node's fourth field is its body, so a support query about an open `let` of range 2 or more takes the slow path.
- **Ids are local to a store.** The same term has unrelated ids in two stores. Only the content hash carries over from one process to the next.

## Sources

- slean:
  - [crates/slean-term/src/node.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/node.rs): `ExprNode`, `LBR_MANY`, `pack_hf`, `support_of`, `support_under`, `finish`.
  - [crates/slean-term/src/ids.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/ids.rs): 32-bit ids and `LOCAL_BIT`.
  - [crates/slean-term/src/hash.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/hash.rs): the content hash and what it leaves out.
  - [crates/slean-term/src/store.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/store.rs): shards, id blocks, `intern`, `freeze`.
  - [crates/slean-term/src/chunked.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/chunked.rs): chunks of 65,536 entries.
  - [crates/slean-term/src/local.rs](https://github.com/vjeux/slean/blob/main/crates/slean-term/src/local.rs): the per-worker overlay.
  - [crates/slean-kernel/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/lib.rs): `decline_if_too_deep`.
  - [crates/slean-kernel/src/nbe/mod.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel/src/nbe/mod.rs): `support` and `support_slow`.
  - [specs/014-fast-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/014-fast-kernel/spec.md): exact supports, declines, the 24-byte node, supports in nodes, and the per-worker support memos, with their measurements.
  - [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md): the instruction, cycle and memory-fill comparison with Gruszka.
- Lean 4 v4.36.0:
  - [src/Lean/Expr.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean) and [src/kernel/expr.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr.cpp): `Expr.Data` and its 20-bit range.
  - [src/kernel/expr_eq_fn.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr_eq_fn.cpp): structural comparison.
  - [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h): the object header.
- Projects and papers:
  - [jasisz/gruszka](https://github.com/jasisz/gruszka).
  - Jean-Christophe Filliâtre and Sylvain Conchon, *Type-safe modular hash-consing*, ML Workshop 2006; the authors' library: [backtracking/ocaml-hashcons](https://github.com/backtracking/ocaml-hashcons).
