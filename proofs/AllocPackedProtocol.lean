/-
Formal verification of the packed `Page::thread_free` word protocol in
`engines/slean-rt-core/src/alloc.rs` (spec 003 FR24, spec 010 FR4;
`runtime/wip-thread-free-word` commit `75cce172b`).

Pure Lean 4 `Init` only: zero Mathlib dependency, zero `sorry`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), checked by `slean` itself (`cargo xtask proof-check`)
and matching stock Lean v4.36.0.

## Scope

0. **Part 0 — Size classes, alignment and the addresses of blocks (`namespace SizeClasses`):** `bin_of`, `bin_size`, `segment_of`,
   `page_of`, `RustAlloc::from_heap` and `heap_size`, and where a block lies: coverage, minimality, alignment to 8 and up to 128, that a
   block's segment and page are found from its address, and that blocks and pages don't overlap. (In `AllocProtocol.lean` until
   Dec 25 2026, whose model of the page's protocol before the packed word is gone with it: `alloc.rs` has no `remote_busy` since
   `46e4d4c0a3`.)

1. **Part 1 — Bit-Packing & Word-Encoding Arithmetic (`section PackedWordArithmetic`):**
   Exact Lean definitions of `TF_FULL`, `TF_CLAIMED`, `TF_FLAGS`, `TF_COUNT_SHIFT`,
   `TF_OFF_SHIFT`, `packWord`, `tfCount`, `tfOff`, `tfFull`, `tfClaimed`, `tfHead`,
   and the bitwise RMW operations (`&&& TF_FLAGS`, `&&& NOT_TF_FLAGS`, `&&& NOT_TF_FULL`,
   `||| TF_FULL`, and `free_remote`'s CAS word construction).
   Proves:
   - Exact round-trips (`tfFull_packWord`, `tfClaimed_packWord`, `tfCount_packWord`,
     `tfOff_packWord`) for all `count < 65536` (max 8192 blocks/page) and `off < 8192`;
   - Zero field overlap and 32-bit fit (`packWord_fits_u32`: `packWord < 2 ^ 31 < 2 ^ 32`);
   - Exact block-address recovery (`tfHead_packWord_some`, `tfHead_packWord_zero`),
     unambiguously distinguishing an empty list (`count == 0`) from block offset `0`;
   - Exact algebraic equivalence of every bitwise RMW (`take_remote`, `drain_remote_pages`,
     `free_local_slow`/`sweep_heap` unfull, `mark_full`, and `free_remote` push/claim CAS)
     to the abstract transitions modeled in Part 2.

   **Part 1b — What Goes Back to the System (`section GivenBack`):** `taken_is_meant`: what the system may take when a range
   is given back to it lies in that range, whatever the size of the system's pages; and `bug_the_header_goes_back`, the
   control: rounded to 4 KiB, an empty segment's range takes its header with it where they have 16 KiB.

2. **Part 2 — Parametric Concurrent Transition System (`section Model`):**
   Models arbitrary unbounded threads, heaps, segments, pages, and block capacities, where a thread owns any number of heaps
   (`State.owns`; `alloc.rs` gives each two since spec 010 FR120, `for_the_process`), across:
   - `free_remote` (L967–1011): pre-CAS retry loop (`frPreCas`), atomic push CAS (`frCasNoClaim`
     vs `frCasClaim`), heap read (`frReadHeap`), and `remote_pages` push (`frPushRemote`);
   - `take_remote` (L726–744): whole-list `fetch_and(TF_FLAGS, Acquire)` when `free == null`;
   - `drain_remote_pages` (L772–785): `remote_pages.swap(null, AcqRel)` followed per-page by
     reading `remote_next`, `fetch_and(!TF_FLAGS, AcqRel)`, `in_full = false`, `queue_push_back`;
   - `alloc_slow` (L788–834): `take_remote`, `extend_free`, `pop`, and `mark_full` CAS
     (`tf_count(w) == 0` → `w | TF_FULL`);
   - `free_block_now` / `free_local_slow` (L918–964): local push (`used -= 1`), `unfull`
     `fetch_and(!TF_FULL, AcqRel)` with `old & TF_CLAIMED == 0` branch, and `free_page`;
   - `sweep_heap` (L1420–1490): `load(Acquire)` checking `TF_CLAIMED == 0 ∧ used == tf_count(w)`
     to free a page (with its remote list unwalked), `sweepUnfull` (`fetch_and(!TF_FULL, AcqRel)`),
     and empty-segment pooling + purging (`SEGMENT_POOL`, `SEGMENTS`, `purge_segment`);
   - `settles`, which `sweep_heap` asks of a page that has blocks in use: the remote list taken as `take_remote` takes it,
     the free blocks behind the last one in use no blocks of the page's any more (`settle`), until `extend_free`;
   - `abandon_heap` / `adopt`.

   **How it's read:** a thread that has several heaps is at one of them at a time, and it's in the middle of one thing at a time (`State.pc`). What a
   heap's owner may do goes by the thread's number in it (`State.owns`), as `free_block_now` asks a block's segment, whichever heap the thread's
   blocks come from just then. `adoptHeap` takes any of the heaps that threads have left. `alloc.rs` keeps them on two lists, one for each kind
   (`ABANDONED`), and takes the last that came to one of these: that's less than what's allowed here.

   **Not here:** the segments of persistent objects (spec 010 FR64), which `new_region` takes from the pool for good. They're no thread's and have no
   pages, and whoever frees a block there only writes its count. And that a thread which has left its heaps takes nothing from them any more: that's
   `abandon_at_exit`'s, and tested (`a_thread_takes_nothing_from_what_it_left`).

| here | in the code | as read |
|---|---|---|
| `ThreadId`: never 0, and no two threads' at once, until the last of a thread's code has run | `engines/slean-os/src/lib.rs` `this_thread` | `9b58efa7` |
| `createHeap`, `adoptHeap` | `engines/slean-rt-core/src/alloc.rs` `new_heap` | `9f5b2c3d` |
| the same: it's the thread's own from here on | `engines/slean-rt-core/src/alloc.rs` `init_heap` | `5fecaa4d` |
| `State.owns`: which one of its heaps a thread's blocks come from changes here, and nothing else | `engines/slean-rt-core/src/alloc.rs` `for_the_process` | `e629e848` |
| `abandonHeap`, for each of a thread's heaps, once it's in none of the thread's places any more | `engines/slean-rt-core/src/alloc.rs` `abandon_at_exit` | `a645e61f` |
| `abandonHeap`, after `sweep_heap` | `engines/slean-rt-core/src/alloc.rs` `abandon_heap` | `7d7b6041` |
| `allocFreshSegment`, `takeSegmentFromPool`; `pageStart` | `engines/slean-rt-core/src/alloc.rs` `new_segment` | `8c96ac2f` |
| `takeSegmentFromPool` | `engines/slean-rt-core/src/alloc.rs` `Pool::take` | `053eda32` |
| `poolEmptySegment` | `engines/slean-rt-core/src/alloc.rs` `Pool::put` | `0a8b0ebc` |
| `purgePooledSegment`: the segment is in no list for as long | `engines/slean-rt-core/src/alloc.rs` `Pool::give_back` | `c6797409` |
| the same | `engines/slean-rt-core/src/alloc.rs` `purge_segment` | `4eb0a605` |
| `reclaimPage`, `sweepUnfullWin`, `sweepUnfullClaimed`, `poolEmptySegment`, `purgePage` | `engines/slean-rt-core/src/alloc.rs` `sweep_heap` | `ffcb5fb8` |
| `allocPage`; `pageEnd`, `pageBlockCount` | `engines/slean-rt-core/src/alloc.rs` `alloc_page` | `cb5e3128` |
| `extendFree`; `blockAddr` | `engines/slean-rt-core/src/alloc.rs` `extend_free` | `fca52c48` |
| `settle`: `upToLast`, `doSettle` | `engines/slean-rt-core/src/alloc.rs` `settles` | `c4fafe81` |
| `allocFast` | `engines/slean-rt-core/src/alloc.rs` `pop` | `bf710080` |
| the same | `engines/slean-rt-core/src/alloc.rs` `alloc_block_now` | `8a4a693c` |
| the same | `engines/slean-rt-core/src/alloc.rs` `alloc_small` | `f327c780` |
| the same | `engines/slean-rt-core/src/alloc.rs` `lean_alloc_object` | `379132d0` |
| `markFullWin`, where the exchange succeeds (else nothing is changed); `takeRemote` and `extendFree` only where there's no free block, `drainStart` first | `engines/slean-rt-core/src/alloc.rs` `alloc_slow` | `e983bd7a` |
| `takeRemote` | `engines/slean-rt-core/src/alloc.rs` `take_remote` | `e39c58f0` |
| `freeLocalNotFull`, `freeLocalFullStart`, where the segment's owner is the thread; else `frStart` | `engines/slean-rt-core/src/alloc.rs` `free_block_now` | `8197773d` |
| `unfullClearWin`, `unfullAlreadyClaimed`, then `reclaimPage` | `engines/slean-rt-core/src/alloc.rs` `free_local_slow` | `6d86bb99` |
| `doFreePage` | `engines/slean-rt-core/src/alloc.rs` `free_page` | `28165cff` |
| `drainStart`, `drainStep`, `drainDone` | `engines/slean-rt-core/src/alloc.rs` `drain_remote_pages` | `ab493b72` |
| `frStart`, `frCasNoClaim` (the thread doesn't touch the page again), `frCasClaim`, `frReadHeap`, `frReadHeapNull` (never comes), `frPushRemote`; a segment without a heap is everybody's and has no pages (SharedBlocks.lean) | `engines/slean-rt-core/src/alloc.rs` `free_remote` | `263aef7c` |
| `PageState.inBinQueue` | `engines/slean-rt-core/src/alloc.rs` `queue_push_front` | `6c4446e1` |
| the same | `engines/slean-rt-core/src/alloc.rs` `queue_push_back` | `9a2269b8` |
| the same | `engines/slean-rt-core/src/alloc.rs` `queue_remove` | `4476364b` |
| `tfCount` | `engines/slean-rt-core/src/alloc.rs` `tf_count` | `39d827ef` |
| `tfHead` | `engines/slean-rt-core/src/alloc.rs` `tf_head` | `da1edf3f` |
| the same: `pageBase` | `engines/slean-rt-core/src/alloc.rs` `page_base` | `5d3939b1` |
| `TF_FULL` | `engines/slean-rt-core/src/alloc.rs` `TF_FULL` | `8821e558` |
| `TF_CLAIMED` | `engines/slean-rt-core/src/alloc.rs` `TF_CLAIMED` | `dd661a55` |
| `TF_FLAGS` | `engines/slean-rt-core/src/alloc.rs` `TF_FLAGS` | `966c15ae` |
| `TF_COUNT_SHIFT` | `engines/slean-rt-core/src/alloc.rs` `TF_COUNT_SHIFT` | `0260877a` |
| `TF_OFF_SHIFT` | `engines/slean-rt-core/src/alloc.rs` `TF_OFF_SHIFT` | `935463b6` |
| `binOf` | `engines/slean-rt-core/src/alloc.rs` `bin_of` | `f68b8c9a` |
| `binSize` | `engines/slean-rt-core/src/alloc.rs` `bin_size` | `eb83a696` |
| `segmentOf` | `engines/slean-rt-core/src/alloc.rs` `segment_of` | `21699dc3` |
| `pageIdxOf` | `engines/slean-rt-core/src/alloc.rs` `page_of` | `bf6feefa` |
| `fromHeap` | `engines/slean-rt-core/src/alloc.rs` `from_heap` | `8e6eb078` |
| `heapSize` | `engines/slean-rt-core/src/alloc.rs` `heap_size` | `1250a04f` |
| `MOST_ALIGNED` | `engines/slean-rt-core/src/alloc.rs` `MOST_ALIGNED` | `a1475c8f` |
| `SEG_SHIFT` | `engines/slean-rt-core/src/alloc.rs` `SEG_SHIFT` | `798e0e82` |
| `PAGE_SHIFT` | `engines/slean-rt-core/src/alloc.rs` `PAGE_SHIFT` | `19c8942f` |
| `MEDIUM_MAX` | `engines/slean-rt-core/src/alloc.rs` `MEDIUM_MAX` | `9bd675da` |
| `NBINS` | `engines/slean-rt-core/src/alloc.rs` `NBINS` | `d2361e13` |
| `wholePages` | `engines/slean-rt-core/src/alloc.rs` `whole_pages` | `5c3e8915` |
| `Taken`. (What's split before is asked for with a page of the system's that lies in the same range.) | `engines/slean-rt-core/src/alloc.rs` `give_back` | `5548bab9` |

   ### C++20 / Rust Weak-Memory Ordering & ABA Audit (`75cce172b`)
   1. **Single-variable coherence (`Page::thread_free`):** Eliminating `remote_busy`, `in_remote`,
      and atomic `in_full` puts ALL synchronization between owner and remote freers onto one
      atomic `usize` (`Page::thread_free`), so no cross-variable store-load Dekker pair exists
      (closing the ARM64 reordering class of commit `3e789917a`).
   2. **`free_remote` CAS (`AcqRel` / `Relaxed`) ↔ `take_remote` `fetch_and(TF_FLAGS, Acquire)`:**
      Every remote push writes `(*b).next = tf_head(pg, w)` sequenced-before `CAS(..., AcqRel)`.
      `take_remote`'s `fetch_and(TF_FLAGS, Acquire)` reads the latest value in the release sequence
      of `thread_free` RMWs, so every pushed block's `(*b).next` write happens-before the owner's
      traversal in `pop`. The preceding `Relaxed` empty check (`tf_count(load(Relaxed)) == 0`) is
      safe: if it returns `false` on a stale 0, `alloc_slow` falls through to `mark_full`'s CAS
      requiring `tf_count(w) == 0`, which fails if a block arrived and requeues the page.
   3. **`free_remote` claim CAS → `remote_pages` CAS (`AcqRel`) ↔ `drain_remote_pages` `swap(AcqRel)` → `fetch_and(!TF_FLAGS, AcqRel)`:**
      At most one thread wins `claim = (w & TF_FLAGS == TF_FULL)` and sets `TF_CLAIMED`. It writes
      `(*pg).remote_next` sequenced-before `remote_pages` CAS (`AcqRel`), which synchronizes-with
      `drain_remote_pages`'s `remote_pages.swap(null, AcqRel)`, which is sequenced-before reading
      `(*pg).remote_next` and clearing `TF_FLAGS` via `fetch_and(!TF_FLAGS, AcqRel)`. Thus
      `(*pg).remote_next` is race-free, and the claimer finishes touching `pg` strictly before
      `TF_CLAIMED` is cleared.
   4. **`sweep_heap` `load(Acquire)` / `free_local_slow` `load(Acquire)` → `free_page` `thread_free.store(0, Relaxed)`:**
      When `used == tf_count(w)` and `w & TF_CLAIMED == 0`, every block handed out is back (`live`
      and `preCas` are empty) and no claimer exists. `load(Acquire)` synchronizes-with the release
      sequence of all `free_remote` `AcqRel` CASes that pushed those blocks, so all prior accesses
      to `thread_free` happen-before `free_page`'s `store(0, Relaxed)`. Any future reuse of `pg`
      on another heap happens-after `SEGMENT_POOL`'s mutex unlock/lock; reuse on the same heap is
      sequenced-after `free_page`.
   5. **ABA analysis on `thread_free`:** Push-only Treiber CAS in `free_remote` NEVER dereferences
      `tf_head(pg, w)` before the CAS — it only writes `(*b).next = tf_head(pg, w)`. If `take_remote`
      drains the list and a later remote free restores the exact same `(off, count, flags)` bit
      pattern, `tf_head(pg, w)` is STILL the live head of `thread_free` with count `tf_count(w)`, so
      the CAS installs a completely valid `b -> head -> ...` list of length `count + 1`. Popping is
      performed solely by the owner's single-instruction `fetch_and(TF_FLAGS)` (no CAS over `next`).
      Therefore the protocol is 100% immune to ABA.

3. **Part 3 — Positive-Control Counterexample (`section PositiveControls`):**
   - `bug_packed_without_claim_guard`: proves that if `sweep_heap` frees a page with
     `used == tf_count(w)` without checking `w & TF_CLAIMED == 0`, a claiming thread pushes the
     reassigned page onto `H1.remote_pages` after `H2` owns it → cross-heap page UAF.

4. **Part 4 & Part 5 — Inductive Invariant & Main Safety Theorems (`section InductiveInvariant`, `section SafetyTheorems`):**
   For arbitrary unbounded threads, heaps, segments, pages, and block capacities in `.fixed`:
   - `packed_no_page_uaf` (Theorem 1: no page freed/reassigned under `free_remote`, no null-heap
     dereference, `drain_remote_pages` only touches its own heap's assigned pages);
   - `packed_block_partition_and_conservation` (Theorem 2: exact 4-way disjoint block partition
     `live ⊔ preCas ⊔ free ⊔ threadFree ⊔ [bump, cap)` and conservation equations);
   - `packed_queue_and_handoff_safety` (Theorem 3: `remote_pages` `Nodup` and single-heap
     exclusivity, exact 3-way exclusive `TF_CLAIMED` token ownership / `remote_next` data-race
     freedom, `inFull = (tfFull || tfClaimed)` proving **zero stranded full pages / zero lost
     wakeups**, bin-queue coherence, and zero leaked segments across `SEGMENT_POOL` / `abandon` /
     `adopt`);
   - `packed_purge_safety` (Theorem 4: purged pages are unassigned, empty, and quiescent).
   - `packed_purged_page_untouched` (Theorem 5: and no thread's step touches one, but its owner's `alloc_page`, whose
     blocks begin at its start). When the owner gives memory back is no part of the step: an idle worker, a declaration's
     end, a busy thread between two tasks, a thread's exit.
   - `packed_purged_rest_untouched` (Theorem 6: the same of what `settles` gives back behind a page's last block in use. No
     block is there, and no thread's step makes one there but its owner's `extend_free` or `alloc_page`, which ask for the
     memory first). How `settles` finds that block: `free_as_they_begin`, and `no_whole_page_behind` where there's nothing to give back.
-/

namespace AllocPackedProtocol

/-!
## Part 0: Size-Class, Alignment, and Pointer-Bitmask Arithmetic (from `AllocProtocol.lean`, Dec 25 2026)

Exact translations of `alloc.rs:L21-50, L411-421, L538-550, L588-597, L1960-1972`.
-/

namespace SizeClasses

section Arithmetic

def SEG_SHIFT : Nat := 22
def SEG_SIZE : Nat := 2 ^ SEG_SHIFT        -- 4 MiB = 4,194,304
def PAGE_SHIFT : Nat := 16
def PAGE_SIZE : Nat := 2 ^ PAGE_SHIFT      -- 64 KiB = 65,536
def PAGES_PER_SEG : Nat := SEG_SIZE / PAGE_SIZE  -- 64
def MEDIUM_MAX : Nat := 32 * 1024          -- 32,768
def NBINS : Nat := 128 + 8 * 5             -- 168
/-- How far a block of the heap can be aligned (`MOST_ALIGNED`). -/
def MOST_ALIGNED : Nat := 128

/-- Floor log2 for `n ≥ 1`, equal to `usize::BITS - 1 - n.leading_zeros()` (`alloc.rs:L37`). -/
def floorLog2 (n : Nat) : Nat :=
  if _ : n ≤ 1 then 0 else floorLog2 (n / 2) + 1
termination_by n
decreasing_by omega

/-- Exact Lean specification of `bin_of(sz)` (`alloc.rs:L32-40`). -/
def binOf (sz : Nat) : Nat :=
  if sz ≤ 1024 then
    (max sz 1 - 1) / 8
  else
    let k := floorLog2 (sz - 1)
    128 + (k - 10) * 8 + (((sz - 1) / (2 ^ (k - 3))) % 8)

/-- Exact Lean specification of `bin_size(bin)` (`alloc.rs:L42-50`). -/
def binSize (bin : Nat) : Nat :=
  if bin < 128 then
    (bin + 1) * 8
  else
    let k := (bin - 128) / 8 + 10
    let j := (bin - 128) % 8
    2 ^ k + (j + 1) * 2 ^ (k - 3)

/-- Exact Lean specification of `RustAlloc::from_heap` (`alloc.rs:L1961-1963`). -/
def fromHeap (size align : Nat) : Bool :=
  decide (align ≤ MOST_ALIGNED ∧ size ≤ MEDIUM_MAX)

/-- Exact Lean specification of `RustAlloc::heap_size`.
    Note `(size + align - 1) & !(align - 1) = ((size + align - 1) / align) * align` for a power of two. -/
def heapSize (size align : Nat) : Nat :=
  ((size + align - 1) / align) * align

/-- Exact Lean specification of `segment_of(p)` (`alloc.rs:L412-414`):
    `p & !(SEG_SIZE - 1) = (p / SEG_SIZE) * SEG_SIZE`. -/
def segmentOf (addr : Nat) : Nat :=
  (addr / SEG_SIZE) * SEG_SIZE

/-- Exact Lean specification of `page_of(seg, p)` index (`alloc.rs:L417-421`):
    `(p - seg) >> PAGE_SHIFT = (p - seg) / PAGE_SIZE`. -/
def pageIdxOf (seg addr : Nat) : Nat :=
  (addr - seg) / PAGE_SIZE

/-- Start address of page `idx` in segment `seg` (`alloc.rs:L541-545`). -/
def pageStart (seg idx segHeader : Nat) : Nat :=
  if idx = 0 then seg + segHeader else seg + idx * PAGE_SIZE

/-- End address of page `idx` in segment `seg` (`alloc.rs:L589-590`). -/
def pageEnd (seg idx : Nat) : Nat :=
  seg + (idx + 1) * PAGE_SIZE

/-- Number of blocks of size `bsize` fitting in page `idx` (`alloc.rs:L591`). -/
def pageBlockCount (seg idx segHeader bsize : Nat) : Nat :=
  (pageEnd seg idx - pageStart seg idx segHeader) / bsize

/-- Address of block `j` in page `idx` (`alloc.rs:L595-596, L735`). -/
def blockAddr (seg idx segHeader bsize j : Nat) : Nat :=
  pageStart seg idx segHeader + j * bsize

/-! ### Helper lemmas for `floorLog2` and power-of-two bounds -/

private theorem floorLog2_spec {n : Nat} (hn : 1 ≤ n) :
    2 ^ floorLog2 n ≤ n ∧ n < 2 ^ (floorLog2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold floorLog2
    by_cases h1 : n ≤ 1
    · have : n = 1 := by omega
      subst this; simp
    · simp only [h1, ↓reduceDIte]
      have hhalf : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      have ⟨hlo, hhi⟩ := ih (n / 2) hlt hhalf
      constructor
      · rw [Nat.pow_succ]
        have : 2 ^ floorLog2 (n / 2) * 2 ≤ (n / 2) * 2 := Nat.mul_le_mul_right 2 hlo
        omega
      · rw [Nat.pow_succ, Nat.pow_succ]
        have : 2 ^ (floorLog2 (n / 2) + 1) = 2 ^ floorLog2 (n / 2) * 2 := Nat.pow_succ ..
        omega

private theorem floorLog2_range {n : Nat} (hlo : 1024 ≤ n) (hhi : n < 32768) :
    10 ≤ floorLog2 n ∧ floorLog2 n ≤ 14 := by
  have ⟨hl, hr⟩ := floorLog2_spec (by omega : 1 ≤ n)
  constructor
  · cases Nat.lt_or_ge (floorLog2 n) 10 with
    | inl hlt =>
      have hk : floorLog2 n + 1 ≤ 10 := by omega
      have hp : 2 ^ (floorLog2 n + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hk
      have h10 : 2 ^ 10 = 1024 := by decide
      omega
    | inr hge => exact hge
  · cases Nat.lt_or_ge 14 (floorLog2 n) with
    | inr hle => exact hle
    | inl hgt =>
      have hk : 15 ≤ floorLog2 n := by omega
      have hp : 2 ^ 15 ≤ 2 ^ floorLog2 n := Nat.pow_le_pow_right (by omega) hk
      have h15 : 2 ^ 15 = 32768 := by decide
      omega

/-! ### Main Arithmetic Theorems (Part 1) -/

/-- `bin_of(sz) < NBINS` for every valid small/medium allocation size `1 ≤ sz ≤ MEDIUM_MAX`. -/
theorem binOf_lt_nbins {sz : Nat} (h1 : 1 ≤ sz) (h2 : sz ≤ MEDIUM_MAX) :
    binOf sz < NBINS := by
  unfold binOf NBINS MEDIUM_MAX at *
  split
  · omega
  · next hgt =>
    dsimp only
    have ⟨hklo, hkhi⟩ := floorLog2_range (n := sz - 1) (by omega) (by omega)
    have hmod : (sz - 1) / 2 ^ (floorLog2 (sz - 1) - 3) % 8 < 8 := Nat.mod_lt _ (by omega)
    omega

/-- `bin_size(bin_of(sz)) ≥ sz` for every `1 ≤ sz ≤ MEDIUM_MAX`. -/
theorem binOf_covers {sz : Nat} (h1 : 1 ≤ sz) (h2 : sz ≤ MEDIUM_MAX) :
    sz ≤ binSize (binOf sz) := by
  unfold binOf MEDIUM_MAX at *
  split
  · next hle =>
    have hlt : (max sz 1 - 1) / 8 < 128 := by omega
    unfold binSize
    simp only [hlt, ↓reduceIte]
    omega
  · next hgt =>
    dsimp only
    generalize hm : sz - 1 = m
    generalize hk : floorLog2 m = k
    have ⟨hklo, hkhi⟩ := floorLog2_range (n := m) (by omega) (by omega)
    have ⟨hlo, hhi⟩ := floorLog2_spec (n := m) (by omega)
    rw [hk] at hklo hkhi hlo hhi
    generalize hstep : 2 ^ (k - 3) = step
    have hstep_pos : 0 < step := by rw [← hstep]; exact Nat.pow_pos (by omega)
    have hpow : 2 ^ k = 8 * step := by
      rw [← hstep]
      have : k = (k - 3) + 3 := by omega
      conv => lhs; rw [this, Nat.pow_add]
      have : 2 ^ 3 = 8 := by decide
      rw [this, Nat.mul_comm]
    have hq_lo : 8 ≤ m / step := (Nat.le_div_iff_mul_le hstep_pos).mpr (by omega)
    have hq_hi : m / step < 16 := by
      have h2k : 2 ^ (k + 1) = 16 * step := by rw [Nat.pow_succ, hpow]; omega
      exact (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by omega)
    generalize hj : (m / step) % 8 = j
    have hj_eq : m / step = 8 + j := by omega
    have hbin_ge : ¬ (128 + (k - 10) * 8 + j < 128) := by omega
    unfold binSize
    simp only [hbin_ge, ↓reduceIte]
    have hdiv8 : ((128 + (k - 10) * 8 + j) - 128) / 8 + 10 = k := by omega
    have hmod8 : ((128 + (k - 10) * 8 + j) - 128) % 8 = j := by omega
    rw [hdiv8, hmod8, hstep]
    have hrem : m < (m / step + 1) * step := by
      have := Nat.div_add_mod m step
      have := Nat.mod_lt m hstep_pos
      have : (m / step + 1) * step = step * (m / step) + step := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hcalc : 2 ^ k + (j + 1) * step = (m / step + 1) * step := by
      rw [hpow, hj_eq]
      have : (8 + j + 1) * step = 8 * step + (j + 1) * step := by
        rw [Nat.add_assoc, Nat.add_mul]
      omega
    omega

/-- Minimality: `bin_size(bin_of(sz) - 1) < sz` whenever `bin_of(sz) > 0`. -/
theorem binOf_minimal {sz : Nat} (h1 : 1 ≤ sz) (h2 : sz ≤ MEDIUM_MAX) (hpos : 0 < binOf sz) :
    binSize (binOf sz - 1) < sz := by
  unfold MEDIUM_MAX at h2
  unfold binOf at hpos ⊢
  by_cases hle : sz ≤ 1024
  · simp only [hle, ↓reduceIte] at hpos ⊢
    have hlt : (max sz 1 - 1) / 8 - 1 < 128 := by omega
    unfold binSize
    simp only [hlt, ↓reduceIte]
    omega
  · simp only [hle, ↓reduceIte] at hpos ⊢
    generalize hm : sz - 1 = m
    generalize hk : floorLog2 m = k
    have ⟨hklo, hkhi⟩ := floorLog2_range (n := m) (by omega) (by omega)
    have ⟨hlo, hhi⟩ := floorLog2_spec (n := m) (by omega)
    rw [hk] at hklo hkhi hlo hhi
    generalize hstep : 2 ^ (k - 3) = step
    have hstep_pos : 0 < step := by rw [← hstep]; exact Nat.pow_pos (by omega)
    have hpow : 2 ^ k = 8 * step := by
      rw [← hstep]
      have : k = (k - 3) + 3 := by omega
      conv => lhs; rw [this, Nat.pow_add]
      have : 2 ^ 3 = 8 := by decide
      rw [this, Nat.mul_comm]
    have hq_lo : 8 ≤ m / step := (Nat.le_div_iff_mul_le hstep_pos).mpr (by omega)
    have hq_hi : m / step < 16 := by
      have h2k : 2 ^ (k + 1) = 16 * step := by rw [Nat.pow_succ, hpow]; omega
      exact (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by omega)
    generalize hj : (m / step) % 8 = j
    have hj_eq : m / step = 8 + j := by omega
    have hmul_le : (m / step) * step ≤ m := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le m step
    by_cases hj0 : j = 0
    · by_cases hk10 : k = 10
      · have hbin : 128 + (k - 10) * 8 + j - 1 = 127 := by omega
        rw [hbin]
        have : binSize 127 = 1024 := by decide
        omega
      · have hge : ¬ (128 + (k - 10) * 8 + j - 1 < 128) := by omega
        unfold binSize
        simp only [hge, ↓reduceIte]
        have hd : (128 + (k - 10) * 8 + j - 1 - 128) / 8 + 10 = k - 1 := by omega
        have hm' : (128 + (k - 10) * 8 + j - 1 - 128) % 8 = 7 := by omega
        rw [hd, hm']
        have hpow_prev : 2 ^ (k - 1) + (7 + 1) * 2 ^ (k - 1 - 3) = 2 ^ k := by
          have hk1 : k - 1 = (k - 4) + 3 := by omega
          have hk4 : k - 1 - 3 = k - 4 := by omega
          have hk0 : k = (k - 1) + 1 := by omega
          rw [hk4]
          have h23 : 2 ^ (k - 1) = 8 * 2 ^ (k - 4) := by
            conv => lhs; rw [hk1, Nat.pow_add]
            have : 2 ^ 3 = 8 := by decide
            rw [this, Nat.mul_comm]
          conv => rhs; rw [hk0, Nat.pow_succ]
          omega
        rw [hpow_prev]
        omega
    · have hge : ¬ (128 + (k - 10) * 8 + j - 1 < 128) := by omega
      unfold binSize
      simp only [hge, ↓reduceIte]
      have hd : (128 + (k - 10) * 8 + j - 1 - 128) / 8 + 10 = k := by omega
      have hm' : (128 + (k - 10) * 8 + j - 1 - 128) % 8 = j - 1 := by omega
      rw [hd, hm', hstep]
      have hcalc : 2 ^ k + (j - 1 + 1) * step = (m / step) * step := by
        have hjp : j - 1 + 1 = j := by omega
        rw [hjp, hpow, hj_eq, Nat.add_mul]
      omega

/-- The top bin equals `MEDIUM_MAX` (`alloc.rs:L2180`). -/
theorem binSize_last : binSize (NBINS - 1) = MEDIUM_MAX := by decide

/-- Every bin size is a positive multiple of 8. -/
theorem binSize_dvd_8 {bin : Nat} : 8 ∣ binSize bin ∧ 0 < binSize bin := by
  unfold binSize
  split
  · constructor
    · exact ⟨bin + 1, by omega⟩
    · omega
  · dsimp only
    generalize hk : (bin - 128) / 8 + 10 = k
    have hklo : 10 ≤ k := by omega
    have hpow8 : 8 ∣ 2 ^ (k - 3) := by
      have : k - 3 = 3 + (k - 6) := by omega
      rw [this, Nat.pow_add]
      exact ⟨2 ^ (k - 6), rfl⟩
    have hpowk : 8 ∣ 2 ^ k := by
      have : k = 3 + (k - 3) := by omega
      rw [this, Nat.pow_add]
      exact ⟨2 ^ (k - 3), rfl⟩
    constructor
    · exact Nat.dvd_add hpowk (Nat.dvd_trans hpow8 (Nat.dvd_mul_left _ _))
    · have : 0 < 2 ^ k := Nat.pow_pos (by omega)
      omega

/-- For any size `1 ≤ sz ≤ MEDIUM_MAX` that is a multiple of `2 ^ e`, where that is 128 at the most, `binSize (binOf sz)` is one, too: what's aligned so stays
    so in its size class. -/
theorem binSize_binOf_dvd {sz e : Nat} (h1 : 1 ≤ sz) (h2 : sz ≤ MEDIUM_MAX) (he : e ≤ 7) (h : 2 ^ e ∣ sz) :
    2 ^ e ∣ binSize (binOf sz) := by
  by_cases he3 : e ≤ 3
  · -- (every class is a multiple of 8)
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 he3) binSize_dvd_8.1
  have h8 : 8 ∣ sz := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3 ≤ e)) h
  unfold binOf
  split
  · next hle =>
    -- (up to 1024 a multiple of 8 is a class of its own)
    have hlt : (max sz 1 - 1) / 8 < 128 := by omega
    unfold binSize
    simp only [hlt, ↓reduceIte]
    have hbin : ((max sz 1 - 1) / 8 + 1) * 8 = sz := by omega
    rw [hbin]; exact h
  · next hgt =>
    -- (above it each is a multiple of 128)
    dsimp only
    have ⟨hklo, _⟩ := floorLog2_range (n := sz - 1) (by omega) (by unfold MEDIUM_MAX at h2; omega)
    generalize hk : floorLog2 (sz - 1) = k at hklo ⊢
    generalize hj : (sz - 1) / 2 ^ (k - 3) % 8 = j
    have hge : ¬ (128 + (k - 10) * 8 + j < 128) := by omega
    unfold binSize
    simp only [hge, ↓reduceIte]
    have hd : (128 + (k - 10) * 8 + j - 128) / 8 + 10 = k := by omega
    have hm' : (128 + (k - 10) * 8 + j - 128) % 8 = j := by omega
    rw [hd, hm']
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _))

/-- `RustAlloc::from_heap` + `heap_size` properties, for an alignment as Rust has it, a power of two:
    1. `heapSize` covers `size` and stays `≤ MEDIUM_MAX`, and `≤ 4096` where `size` is (`RustAlloc::alloc` looks such a one up in a table).
    2. It is a multiple of `align`, and so is `binSize (binOf (heapSize ...))` (when `size ≥ 1`).
    3. `alloc`, `dealloc`, and `realloc` agree on routing because `fromHeap` depends only on
       `(size, align)`. -/
theorem rustAlloc_routing_and_alignment {size e : Nat}
    (hfh : fromHeap size (2 ^ e) = true) :
    size ≤ heapSize size (2 ^ e) ∧
    heapSize size (2 ^ e) ≤ MEDIUM_MAX ∧
    (size ≤ 4096 → heapSize size (2 ^ e) ≤ 4096) ∧
    2 ^ e ∣ heapSize size (2 ^ e) ∧
    (1 ≤ size → 2 ^ e ∣ binSize (binOf (heapSize size (2 ^ e)))) := by
  unfold fromHeap at hfh
  simp only [decide_eq_true_eq] at hfh
  obtain ⟨halign, hsz⟩ := hfh
  have he : e ≤ 7 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 halign
  have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
  have hdvd : 2 ^ e ∣ heapSize size (2 ^ e) := ⟨(size + 2 ^ e - 1) / 2 ^ e, Nat.mul_comm ..⟩
  have hge : size ≤ heapSize size (2 ^ e) := by
    unfold heapSize
    have := Nat.lt_div_mul_add (a := size + 2 ^ e - 1) hpos
    omega
  -- (what it's rounded up to is no more than any multiple of `2 ^ e` that's as large)
  have least : ∀ {m}, 2 ^ e ∣ m → size ≤ m → heapSize size (2 ^ e) ≤ m := by
    intro m ⟨q, hq⟩ hm
    unfold heapSize
    have h3 : (size + 2 ^ e - 1) / 2 ^ e ≤ q := by
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).2 ?_)
      rw [Nat.succ_mul, Nat.mul_comm q]; omega
    calc _ ≤ q * 2 ^ e := Nat.mul_le_mul_right _ h3
      _ = m := by rw [hq, Nat.mul_comm]
  have hle : heapSize size (2 ^ e) ≤ MEDIUM_MAX := least (Nat.pow_dvd_pow 2 (by omega : e ≤ 15)) hsz
  refine ⟨hge, hle, least (Nat.pow_dvd_pow 2 (by omega : e ≤ 12)), hdvd, fun h1 => ?_⟩
  exact binSize_binOf_dvd (by omega) hle he hdvd

/-- Block address lies strictly inside its page `[pageStart, pageEnd)` and inside its segment
    `[seg + segHeader, seg + SEG_SIZE)`. -/
theorem blockAddr_bounds {seg idx segHeader bsize j : Nat}
    (hidx : idx < PAGES_PER_SEG)
    (hhdr : segHeader ≤ PAGE_SIZE)
    (hbpos : 0 < bsize)
    (hj : j < pageBlockCount seg idx segHeader bsize) :
    pageStart seg idx segHeader ≤ blockAddr seg idx segHeader bsize j ∧
    blockAddr seg idx segHeader bsize j + bsize ≤ pageEnd seg idx ∧
    seg ≤ blockAddr seg idx segHeader bsize j ∧
    blockAddr seg idx segHeader bsize j + bsize ≤ seg + SEG_SIZE := by
  have hcnt : (j + 1) * bsize ≤ pageEnd seg idx - pageStart seg idx segHeader := by
    unfold pageBlockCount at hj
    have h1 : j + 1 ≤ (pageEnd seg idx - pageStart seg idx segHeader) / bsize := by omega
    calc (j + 1) * bsize
        ≤ ((pageEnd seg idx - pageStart seg idx segHeader) / bsize) * bsize :=
          Nat.mul_le_mul_right bsize h1
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hmul : (j + 1) * bsize = j * bsize + bsize := by rw [Nat.add_mul, Nat.one_mul]
  have hidx64 : idx < 64 := by
    have : PAGES_PER_SEG = 64 := by decide
    omega
  have hseg : (idx + 1) * PAGE_SIZE ≤ SEG_SIZE := by
    have hps : PAGE_SIZE = 65536 := by decide
    have hss : SEG_SIZE = 4194304 := by decide
    rw [hps, hss]
    omega
  unfold blockAddr pageStart pageEnd at hcnt ⊢
  by_cases h0 : idx = 0
  · subst h0
    simp only [↓reduceIte] at hcnt ⊢
    omega
  · simp only [h0, ↓reduceIte] at hcnt ⊢
    have : idx * PAGE_SIZE ≤ (idx + 1) * PAGE_SIZE := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega

/-- Exact pointer-to-segment inversion: `segment_of(blockAddr) = seg` for every block in a
    `SEG_SIZE`-aligned segment (`alloc.rs:L412-414`). -/
theorem segmentOf_blockAddr {seg idx segHeader bsize j : Nat}
    (halign : SEG_SIZE ∣ seg)
    (hidx : idx < PAGES_PER_SEG)
    (hhdr : segHeader ≤ PAGE_SIZE)
    (hbpos : 0 < bsize)
    (hj : j < pageBlockCount seg idx segHeader bsize) :
    segmentOf (blockAddr seg idx segHeader bsize j) = seg := by
  have ⟨_, _, hlo, hhi⟩ := blockAddr_bounds hidx hhdr hbpos hj
  obtain ⟨q, rfl⟩ := halign
  unfold segmentOf
  have hpos : 0 < SEG_SIZE := by decide
  have haddr_lt : blockAddr (SEG_SIZE * q) idx segHeader bsize j < (q + 1) * SEG_SIZE := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q SEG_SIZE]; omega
  have hdiv : blockAddr (SEG_SIZE * q) idx segHeader bsize j / SEG_SIZE = q := by
    have h1 : q ≤ blockAddr (SEG_SIZE * q) idx segHeader bsize j / SEG_SIZE :=
      (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hlo)
    have h2 : blockAddr (SEG_SIZE * q) idx segHeader bsize j / SEG_SIZE < q + 1 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr haddr_lt
    omega
  rw [hdiv, Nat.mul_comm]

/-- Exact pointer-to-page inversion: `page_of(seg, blockAddr) = idx` (`alloc.rs:L417-421`). -/
theorem pageIdxOf_blockAddr {seg idx segHeader bsize j : Nat}
    (hidx : idx < PAGES_PER_SEG)
    (hhdr : segHeader ≤ PAGE_SIZE)
    (hbpos : 0 < bsize)
    (hj : j < pageBlockCount seg idx segHeader bsize) :
    pageIdxOf seg (blockAddr seg idx segHeader bsize j) = idx := by
  have ⟨hlo, hhi, _, _⟩ := blockAddr_bounds hidx hhdr hbpos hj
  unfold pageIdxOf pageStart pageEnd at *
  have hpos : 0 < PAGE_SIZE := by decide
  split at hlo
  · next h0 =>
    subst h0
    have hlt : blockAddr seg 0 segHeader bsize j - seg < PAGE_SIZE := by omega
    exact Nat.div_eq_of_lt hlt
  · next hne =>
    have hge : idx * PAGE_SIZE ≤ blockAddr seg idx segHeader bsize j - seg := by omega
    have hlt : blockAddr seg idx segHeader bsize j - seg < (idx + 1) * PAGE_SIZE := by omega
    have h1 : idx ≤ (blockAddr seg idx segHeader bsize j - seg) / PAGE_SIZE :=
      (Nat.le_div_iff_mul_le hpos).mpr hge
    have h2 : (blockAddr seg idx segHeader bsize j - seg) / PAGE_SIZE < idx + 1 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega

/-- Block alignment: with `SEG_SIZE`-aligned segment and 256-aligned `segHeader` (`alloc.rs:L110`),
    every block is aligned to `a` whenever `a ∣ 256` and `a ∣ bsize` (so up to 128). -/
theorem blockAddr_aligned {seg idx segHeader bsize j a : Nat}
    (hseg : SEG_SIZE ∣ seg)
    (hhdr : 256 ∣ segHeader)
    (ha256 : a ∣ 256)
    (hab : a ∣ bsize) :
    a ∣ blockAddr seg idx segHeader bsize j := by
  have h256_seg : 256 ∣ SEG_SIZE := ⟨16384, by decide⟩
  have h256_pg : 256 ∣ PAGE_SIZE := ⟨256, by decide⟩
  have ha_seg : a ∣ seg := Nat.dvd_trans ha256 (Nat.dvd_trans h256_seg hseg)
  have ha_hdr : a ∣ segHeader := Nat.dvd_trans ha256 hhdr
  have ha_pg : a ∣ PAGE_SIZE := Nat.dvd_trans ha256 h256_pg
  unfold blockAddr pageStart
  split
  · exact Nat.dvd_add (Nat.dvd_add ha_seg ha_hdr) (Nat.dvd_trans hab (Nat.dvd_mul_left _ _))
  · exact Nat.dvd_add (Nat.dvd_add ha_seg (Nat.dvd_trans ha_pg (Nat.dvd_mul_left _ _)))
      (Nat.dvd_trans hab (Nat.dvd_mul_left _ _))

/-- Non-overlap of distinct blocks within the same page: `[addr(j1), addr(j1)+bsize)` and
    `[addr(j2), addr(j2)+bsize)` are disjoint whenever `j1 ≠ j2`. -/
theorem blocks_in_page_disjoint {seg idx segHeader bsize j1 j2 : Nat}
    (hne : j1 ≠ j2) :
    blockAddr seg idx segHeader bsize j1 + bsize ≤ blockAddr seg idx segHeader bsize j2 ∨
    blockAddr seg idx segHeader bsize j2 + bsize ≤ blockAddr seg idx segHeader bsize j1 := by
  unfold blockAddr
  by_cases hlt : j1 < j2
  · left
    have : (j1 + 1) * bsize ≤ j2 * bsize := Nat.mul_le_mul_right bsize (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · right
    have : (j2 + 1) * bsize ≤ j1 * bsize := Nat.mul_le_mul_right bsize (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Non-overlap of distinct pages within the same segment. -/
theorem pages_in_seg_disjoint {seg idx1 idx2 segHeader bsize1 bsize2 j1 j2 : Nat}
    (hidx1 : idx1 < PAGES_PER_SEG) (hidx2 : idx2 < PAGES_PER_SEG)
    (hhdr : segHeader ≤ PAGE_SIZE)
    (hb1 : 0 < bsize1) (hb2 : 0 < bsize2)
    (hj1 : j1 < pageBlockCount seg idx1 segHeader bsize1)
    (hj2 : j2 < pageBlockCount seg idx2 segHeader bsize2)
    (hne : idx1 ≠ idx2) :
    blockAddr seg idx1 segHeader bsize1 j1 + bsize1 ≤ blockAddr seg idx2 segHeader bsize2 j2 ∨
    blockAddr seg idx2 segHeader bsize2 j2 + bsize2 ≤ blockAddr seg idx1 segHeader bsize1 j1 := by
  have ⟨hlo1, hhi1, _, _⟩ := blockAddr_bounds hidx1 hhdr hb1 hj1
  have ⟨hlo2, hhi2, _, _⟩ := blockAddr_bounds hidx2 hhdr hb2 hj2
  unfold pageStart pageEnd at *
  by_cases hlt : idx1 < idx2
  · left
    have hne2 : idx2 ≠ 0 := by omega
    simp only [hne2, ↓reduceIte] at hlo2
    have : (idx1 + 1) * PAGE_SIZE ≤ idx2 * PAGE_SIZE := Nat.mul_le_mul_right _ (by omega)
    omega
  · right
    have hne1 : idx1 ≠ 0 := by omega
    simp only [hne1, ↓reduceIte] at hlo1
    have : (idx2 + 1) * PAGE_SIZE ≤ idx1 * PAGE_SIZE := Nat.mul_le_mul_right _ (by omega)
    omega

end Arithmetic

end SizeClasses

/-!
## Part 1: Bit-Packing & Word-Encoding Arithmetic (`alloc.rs` L90–129)
-/

section PackedWordArithmetic

def PAGE_SIZE : Nat := 65536         -- 64 KiB
def MAX_BLOCKS : Nat := PAGE_SIZE / 8 -- 8192 (minimum block size is 8 bytes)

def TF_FULL : Nat := 1
def TF_CLAIMED : Nat := 2
def TF_FLAGS : Nat := 3              -- TF_FULL ||| TF_CLAIMED
def TF_COUNT_SHIFT : Nat := 2
def TF_OFF_SHIFT : Nat := 18
def MASK_U32 : Nat := 2 ^ 32 - 1
def NOT_TF_FULL_U32 : Nat := MASK_U32 ^^^ TF_FULL
def NOT_TF_FLAGS_U32 : Nat := MASK_U32 ^^^ TF_FLAGS

def flagBits (full claimed : Bool) : Nat :=
  (if full then TF_FULL else 0) + (if claimed then TF_CLAIMED else 0)

/-- Exact model of the packed `Page::thread_free` word in `alloc.rs` L90–129:
    - bit 0: `TF_FULL`
    - bit 1: `TF_CLAIMED`
    - bits 2..17 (16 bits): `count` (`0..8192`)
    - bits 18..30 (13 bits, masked with 14-bit `0x3fff`): `off = (b - page_base) >> 3` (`0..8191`) -/
def packWord (off count : Nat) (full claimed : Bool) : Nat :=
  (off <<< TF_OFF_SHIFT) ||| (count <<< TF_COUNT_SHIFT) ||| flagBits full claimed

def tfCount (w : Nat) : Nat := (w >>> TF_COUNT_SHIFT) &&& 0xffff
def tfOff (w : Nat) : Nat := (w >>> TF_OFF_SHIFT) &&& 0x3fff
def tfFull (w : Nat) : Bool := (w &&& TF_FULL) != 0
def tfClaimed (w : Nat) : Bool := (w &&& TF_CLAIMED) != 0

/-- Exact model of `tf_head` (L123–129): `none` iff `tf_count(w) == 0`, else `some (pageBase + (off << 3))`. -/
def tfHead (pageBase w : Nat) : Option Nat :=
  if tfCount w == 0 then none
  else some (pageBase + (tfOff w <<< 3))

private theorem testBit_flagBits_0 (full claimed : Bool) :
    (flagBits full claimed).testBit 0 = full := by
  cases full <;> cases claimed <;> decide

private theorem testBit_flagBits_1 (full claimed : Bool) :
    (flagBits full claimed).testBit 1 = claimed := by
  cases full <;> cases claimed <;> decide

private theorem testBit_flagBits_ge2 (full claimed : Bool) {i : Nat} (hi : 2 ≤ i) :
    (flagBits full claimed).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have hfl : flagBits full claimed < 4 := by cases full <;> cases claimed <;> decide
  have hpow : 4 ≤ 2 ^ i := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hi)
  omega

private theorem testBit_packWord {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) (i : Nat) :
    (packWord off count full claimed).testBit i =
      if i = 0 then full
      else if i = 1 then claimed
      else if i < 18 then count.testBit (i - 2)
      else if i < 32 then off.testBit (i - 18)
      else false := by
  unfold packWord TF_OFF_SHIFT TF_COUNT_SHIFT
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp only [show ¬(0 ≥ 18) by decide, show ¬(0 ≥ 2) by decide, decide_false,
      Bool.false_and, Bool.false_or, ↓reduceIte]; exact testBit_flagBits_0 full claimed
  · by_cases h1 : i = 1
    · subst h1; simp only [show ¬(1 ≥ 18) by decide, show ¬(1 ≥ 2) by decide, decide_false,
        Bool.false_and, Bool.false_or, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact testBit_flagBits_1 full claimed
    · have hge2 : 2 ≤ i := by omega
      rw [testBit_flagBits_ge2 full claimed hge2]
      by_cases h18 : i < 18
      · have hnot18 : ¬(18 ≤ i) := by omega
        simp [h0, h1, hge2, h18, hnot18]
      · have hge18 : 18 ≤ i := by omega
        have hcnt_zero : count.testBit (i - 2) = false := by
          apply Nat.testBit_lt_two_pow
          have hpow : 65536 ≤ 2 ^ (i - 2) :=
            Nat.le_trans (by decide : 65536 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        by_cases h32 : i < 32
        · simp [h0, h1, hge2, h18, hge18, h32, hcnt_zero]
        · have hoff_zero : off.testBit (i - 18) = false := by
            apply Nat.testBit_lt_two_pow
            have hpow : 16384 ≤ 2 ^ (i - 18) :=
              Nat.le_trans (by decide : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by omega))
            omega
          simp [h0, h1, hge2, h18, hge18, h32, hcnt_zero, hoff_zero]

private theorem testBit_mask16 (i : Nat) : (0xffff : Nat).testBit i = decide (i < 16) := by
  have h : (0xffff : Nat) = 2 ^ 16 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_mask14 (i : Nat) : (0x3fff : Nat).testBit i = decide (i < 14) := by
  have h : (0x3fff : Nat) = 2 ^ 14 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

theorem tfFull_packWord {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    tfFull (packWord off count full claimed) = full := by
  unfold tfFull TF_FULL
  have hbit0 : ((packWord off count full claimed) &&& 1).testBit 0 = full := by
    rw [Nat.testBit_and, testBit_packWord hoff hcnt 0]; simp
  have hlt2 : (packWord off count full claimed &&& 1) < 2 := by
    have : packWord off count full claimed &&& 1 ≤ 1 := Nat.and_le_right
    omega
  cases full
  · have hzero : packWord off count false claimed &&& 1 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero => simpa using hbit0
      | succ k =>
        rw [Nat.testBit_and, Nat.zero_testBit]
        have : (1 : Nat).testBit (k + 1) = false := by
          apply Nat.testBit_lt_two_pow
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k + 1)
          omega
        simp [this]
    simp [hzero]
  · have hone : packWord off count true claimed &&& 1 = 1 := by
      cases hval : packWord off count true claimed &&& 1 with
      | zero => rw [hval] at hbit0; simp at hbit0
      | succ k => omega
    simp [hone]

theorem tfClaimed_packWord {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    tfClaimed (packWord off count full claimed) = claimed := by
  unfold tfClaimed TF_CLAIMED
  have hbit1 : ((packWord off count full claimed) &&& 2).testBit 1 = claimed := by
    rw [Nat.testBit_and, testBit_packWord hoff hcnt 1]
    have ht21 : (2 : Nat).testBit 1 = true := by decide
    simp [ht21]
  cases claimed
  · have hzero : packWord off count full false &&& 2 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases h1 : i = 1
      · subst h1; simpa [Nat.testBit_and] using hbit1
      · have : (2 : Nat).testBit i = false := by
          cases i with
          | zero => decide
          | succ k =>
            apply Nat.testBit_lt_two_pow
            have : 2 ≤ k + 1 := by omega
            have := Nat.pow_le_pow_right (by decide : 0 < 2) this
            omega
        simp [this]
    simp [hzero]
  · have hne : packWord off count full true &&& 2 ≠ 0 := by
      intro h0; rw [h0] at hbit1; simp at hbit1
    simp [hne]

theorem tfCount_packWord {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    tfCount (packWord off count full claimed) = count := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold tfCount TF_COUNT_SHIFT
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_packWord hoff hcnt (2 + i), testBit_mask16]
  by_cases hi : i < 16
  · have hlt18 : 2 + i < 18 := by omega
    have hne1 : 2 + i ≠ 1 := by omega
    have hsub : 2 + i - 2 = i := by omega
    simp [hne1, hlt18, hi, hsub]
  · have hcz : count.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have := Nat.le_trans (by decide : 65536 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ i))
      omega
    simp [hi, hcz]

theorem tfOff_packWord {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    tfOff (packWord off count full claimed) = off := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold tfOff TF_OFF_SHIFT
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_packWord hoff hcnt (18 + i), testBit_mask14]
  by_cases hi : i < 14
  · have hlt32 : 18 + i < 32 := by omega
    have hge18 : ¬(18 + i < 18) := by omega
    have hne1 : 18 + i ≠ 1 := by omega
    have hsub : 18 + i - 18 = i := by omega
    simp [hne1, hge18, hlt32, hi, hsub]
  · have hoz : off.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have := Nat.le_trans (by decide : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by omega : 14 ≤ i))
      omega
    simp [hi, hoz]

/-- Every valid packed word fits in 31 bits (`< 2^31 < 2^32`), so `Page::thread_free` has zero
    truncation or field overlap on both 32-bit and 64-bit platforms. -/
theorem packWord_fits_u32 {off count : Nat} {full claimed : Bool}
    (hoff : off < MAX_BLOCKS) (hcnt : count ≤ MAX_BLOCKS) :
    packWord off count full claimed < 2 ^ 31 := by
  have hoff14 : off < 16384 := by unfold MAX_BLOCKS PAGE_SIZE at hoff; omega
  have hcnt16 : count < 65536 := by unfold MAX_BLOCKS PAGE_SIZE at hcnt; omega
  have hzero_above : ∀ i, 31 ≤ i → (packWord off count full claimed).testBit i = false := by
    intro i hi
    rw [testBit_packWord hoff14 hcnt16 i]
    have hne0 : i ≠ 0 := by omega
    have hne1 : i ≠ 1 := by omega
    have hge18 : ¬(i < 18) := by omega
    by_cases h32 : i < 32
    · have hi31 : i = 31 := by omega
      subst hi31
      simp only [hne0, hne1, hge18, h32, ↓reduceIte]
      apply Nat.testBit_lt_two_pow
      unfold MAX_BLOCKS PAGE_SIZE at hoff; omega
    · simp [hne0, hne1, hge18, h32]
  have hmod : packWord off count full claimed = packWord off count full claimed % 2 ^ 31 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hlt31 : i < 31
    · simp [hlt31]
    · simp [hlt31, hzero_above i (by omega)]
  rw [hmod]; exact Nat.mod_lt _ (by decide)

/-- Exact round-trip of `tf_head` for any 8-aligned block inside a 64 KiB page (`count ≥ 1`). -/
theorem tfHead_packWord_some {pageBase blk count : Nat} {full claimed : Bool}
    (hlo : pageBase ≤ blk) (hhi : blk < pageBase + PAGE_SIZE) (h8 : 8 ∣ (blk - pageBase))
    (hpos : 0 < count) (hcnt : count ≤ MAX_BLOCKS) :
    let off := (blk - pageBase) >>> 3
    tfHead pageBase (packWord off count full claimed) = some blk := by
  have hoff : (blk - pageBase) >>> 3 < MAX_BLOCKS := by
    rw [Nat.shiftRight_eq_div_pow]; unfold MAX_BLOCKS PAGE_SIZE at *; omega
  have hoff14 : (blk - pageBase) >>> 3 < 16384 := by unfold MAX_BLOCKS PAGE_SIZE at hoff; omega
  have hcnt16 : count < 65536 := by unfold MAX_BLOCKS PAGE_SIZE at hcnt; omega
  dsimp only [tfHead]
  rw [tfCount_packWord hoff14 hcnt16, tfOff_packWord hoff14 hcnt16]
  have hne : (count == 0) = false := by cases count with | zero => omega | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  obtain ⟨k, hk⟩ := h8
  have : (blk - pageBase) / 2 ^ 3 * 2 ^ 3 = blk - pageBase := by omega
  omega

/-- When `count == 0`, `tfHead` returns `none` regardless of `off` or flags. -/
theorem tfHead_packWord_zero {pageBase off : Nat} {full claimed : Bool}
    (hoff : off < 16384) :
    tfHead pageBase (packWord off 0 full claimed) = none := by
  unfold tfHead
  rw [tfCount_packWord hoff (by decide)]
  rfl

/-- `take_remote`'s `fetch_and(TF_FLAGS)` zeroes `off` and `count` while preserving both flags. -/
theorem packWord_take_remote {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    (packWord off count full claimed &&& TF_FLAGS) = packWord 0 0 full claimed := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_packWord hoff hcnt i, testBit_packWord (by decide) (by decide) i]
  cases i with
  | zero => simp [TF_FLAGS]
  | succ i =>
    cases i with
    | zero =>
      have ht31 : TF_FLAGS.testBit 1 = true := by decide
      simp [ht31]
    | succ k =>
      have htf : TF_FLAGS.testBit (k + 2) = false := by
        apply Nat.testBit_lt_two_pow
        have := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k + 2))
        unfold TF_FLAGS; omega
      rw [htf, Bool.and_false]
      by_cases h18 : k + 2 < 18
      · simp [h18]
      · by_cases h32 : k + 2 < 32
        · simp [h18, h32]
        · simp [h18, h32]

/-- `drain_remote_pages`'s `fetch_and(!TF_FLAGS)` clears both flags while preserving `off` and `count`. -/
theorem packWord_clear_flags {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    (packWord off count full claimed &&& NOT_TF_FLAGS_U32) = packWord off count false false := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_packWord hoff hcnt i, testBit_packWord hoff hcnt i]
  unfold NOT_TF_FLAGS_U32 MASK_U32 TF_FLAGS
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  cases i with
  | zero => simp [show (3 : Nat).testBit 0 = true by decide]
  | succ i =>
    cases i with
    | zero => simp [show (3 : Nat).testBit 1 = true by decide]
    | succ k =>
      have h3 : (3 : Nat).testBit (k + 2) = false := by
        apply Nat.testBit_lt_two_pow
        have := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k + 2))
        omega
      by_cases h32 : k + 2 < 32
      · simp [h3, h32]
      · have hge18 : ¬(k + 2 < 18) := by omega
        simp [h3, h32, hge18]

/-- `free_local_slow` / `sweep_heap`'s `fetch_and(!TF_FULL)` clears `TF_FULL` while preserving
    `TF_CLAIMED`, `count`, and `off`. -/
theorem packWord_clear_full {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    (packWord off count full claimed &&& NOT_TF_FULL_U32) = packWord off count false claimed := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_packWord hoff hcnt i, testBit_packWord hoff hcnt i]
  unfold NOT_TF_FULL_U32 MASK_U32 TF_FULL
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  cases i with
  | zero => simp [show (1 : Nat).testBit 0 = true by decide]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      apply Nat.testBit_lt_two_pow
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k + 1)
      omega
    by_cases h32 : k + 1 < 32
    · simp [h1, h32]
    · have hge18 : ¬(k + 1 < 18) := by omega
      have hne0 : k ≠ 0 := by omega
      simp [h1, h32, hge18, hne0]

/-- `alloc_slow`'s `mark_full` (`w | TF_FULL`) sets `TF_FULL` while preserving `TF_CLAIMED`, `count`, `off`. -/
theorem packWord_mark_full {off count : Nat} {full claimed : Bool}
    (hoff : off < 16384) (hcnt : count < 65536) :
    (packWord off count full claimed ||| TF_FULL) = packWord off count true claimed := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, testBit_packWord hoff hcnt i, testBit_packWord hoff hcnt i]
  cases i with
  | zero => simp [TF_FULL]
  | succ k =>
    have h1 : TF_FULL.testBit (k + 1) = false := by
      apply Nat.testBit_lt_two_pow
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k + 1)
      unfold TF_FULL; omega
    simp [h1]

/-- Exact equivalence of `free_remote`'s CAS new-word construction (L979–983) to `packWord`:
    `claim = (w & TF_FLAGS == TF_FULL)`, `new = (off << 18) | ((tfCount w + 1) << 2) | (w & TF_FLAGS) | (if claim then TF_CLAIMED else 0)`. -/
theorem packWord_free_remote_push {oldOff newOff count : Nat} {full claimed : Bool}
    (holdOff : oldOff < 16384) (hnewOff : newOff < MAX_BLOCKS) (hcnt : count < MAX_BLOCKS) :
    let w := packWord oldOff count full claimed
    let claim := (w &&& TF_FLAGS) == TF_FULL
    let newW := (newOff <<< TF_OFF_SHIFT) ||| ((tfCount w + 1) <<< TF_COUNT_SHIFT) |||
                (w &&& TF_FLAGS) ||| (if claim then TF_CLAIMED else 0)
    claim = (full && !claimed) ∧
    newW = packWord newOff (count + 1) full (claimed || (full && !claimed)) := by
  have hcnt16 : count < 65536 := by unfold MAX_BLOCKS PAGE_SIZE at hcnt; omega
  have hcnt1_16 : count + 1 < 65536 := by unfold MAX_BLOCKS PAGE_SIZE at hcnt; omega
  have hnew14 : newOff < 16384 := by unfold MAX_BLOCKS PAGE_SIZE at hnewOff; omega
  have hwfl : (packWord oldOff count full claimed &&& TF_FLAGS) = flagBits full claimed := by
    rw [packWord_take_remote holdOff hcnt16]
    unfold packWord; simp
  have hclaim : ((packWord oldOff count full claimed &&& TF_FLAGS) == TF_FULL) = (full && !claimed) := by
    rw [hwfl]; cases full <;> cases claimed <;> decide
  refine ⟨hclaim, ?_⟩
  rw [hclaim, hwfl, tfCount_packWord holdOff hcnt16]
  unfold packWord
  have hfl_or : (flagBits full claimed ||| (if (full && !claimed) = true then TF_CLAIMED else 0)) =
      flagBits full (claimed || (full && !claimed)) := by
    cases full <;> cases claimed <;> decide
  rw [Nat.or_assoc, hfl_or]

end PackedWordArithmetic

/-!
## Part 1b: What Goes Back to the System (`give_back`)
-/

section GivenBack

/-- Where the first page of the system's begins that lies at or behind `a`, its pages being of `page` bytes. -/
def nextPage (page a : Nat) : Nat := (a + page - 1) / page * page

/-- Exact model of `whole_pages`. -/
def wholePages (page start stop : Nat) : Nat × Nat := (nextPage page start, stop / page * page)

/-- Whether the system may take byte `b` when `[start, stop)` is given back to it: each page of its own that the range
    touches, as a whole. (Linux refuses a range that begins inside a page. That is less.) -/
def Taken (page start stop b : Nat) : Prop :=
  start < stop ∧ start / page * page ≤ b ∧ b < nextPage page stop

/-- **What the system takes lies in the range that was meant,** whatever the size of its pages: no page header beside it,
    and no page that has a bin. -/
theorem taken_is_meant {page start stop b : Nat} (h : 0 < page)
    (ht : Taken page (wholePages page start stop).1 (wholePages page start stop).2 b) : start ≤ b ∧ b < stop := by
  obtain ⟨hlt, hlo, hhi⟩ := ht
  simp only [wholePages, nextPage] at *
  have r1 := Nat.div_add_mod (start + page - 1) page
  have r2 := Nat.mod_lt (start + page - 1) h
  rw [Nat.mul_comm] at r1
  have r3 := Nat.div_mul_le_self stop page
  rw [Nat.mul_div_cancel _ h] at hlo
  have r4 : (stop / page * page + page - 1) / page = stop / page := by
    rw [show stop / page * page + page - 1 = (page - 1) + page * (stop / page) by
      rw [Nat.mul_comm page]; omega, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [r4] at hhi
  omega

/-- Positive control: the range of an empty segment, whose header has 5,888 bytes, rounded to 4 KiB as it was before
    Dec 25 2026. A system with pages of 16 KiB may take the segment's first byte, which is the header's. -/
theorem bug_the_header_goes_back : Taken 16384 (nextPage 4096 5888) (4 * 1024 * 1024) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end GivenBack

/-!
## Part 2: List Helpers & Parametric Concurrent Transition System (`75cce172b`)
-/

section ListHelpers

private theorem perm_move_head_to_first {α : Type} {x : α} {a b c d : List α} :
    ((x :: a) ++ b ++ c ++ d).Perm (a ++ b ++ (x :: c) ++ d) := by
  have h1 : ((x :: a) ++ b ++ c ++ d) = x :: ((a ++ b) ++ (c ++ d)) := by simp [List.append_assoc]
  have h2 : (a ++ b ++ (x :: c) ++ d) = (a ++ b) ++ x :: (c ++ d) := by simp [List.append_assoc]
  rw [h1, h2]; exact List.perm_middle.symm

private theorem perm_move_first_to_third {α : Type} [BEq α] [LawfulBEq α]
    {x : α} {a b c d : List α} (hx : x ∈ a) :
    (a.erase x ++ b ++ (x :: c) ++ d).Perm (a ++ b ++ c ++ d) :=
  perm_move_head_to_first.symm.trans
    (List.Perm.append_right d (List.Perm.append_right c (List.Perm.append_right b (List.perm_cons_erase hx).symm)))

private theorem perm_move_first_to_second {α : Type} [BEq α] [LawfulBEq α]
    {x : α} {a b c d : List α} (hx : x ∈ a) :
    (a.erase x ++ (x :: b) ++ c ++ d).Perm (a ++ b ++ c ++ d) := by
  have h1 : (a.erase x ++ (x :: b)).Perm (x :: (a.erase x ++ b)) := List.perm_middle
  have h2 : (x :: (a.erase x ++ b)).Perm (a ++ b) := List.Perm.append_right b (List.perm_cons_erase hx).symm
  exact List.Perm.append_right d (List.Perm.append_right c (h1.trans h2))

private theorem perm_move_second_to_fourth {α : Type} {x : α} {a b b' c d : List α}
    (hb : (x :: b').Perm b) :
    (a ++ b' ++ c ++ (x :: d)).Perm (a ++ b ++ c ++ d) := by
  have h1 : (a ++ b' ++ c ++ (x :: d)).Perm (x :: (a ++ b' ++ c ++ d)) := List.perm_middle
  have h2 : (x :: (a ++ b' ++ c ++ d)).Perm (a ++ (x :: b') ++ c ++ d) := by
    have hm : (a ++ (x :: b')).Perm (x :: (a ++ b')) := List.perm_middle
    exact List.Perm.append_right d (List.Perm.append_right c hm.symm)
  have h3 : (a ++ (x :: b') ++ c ++ d).Perm (a ++ b ++ c ++ d) :=
    List.Perm.append_right d (List.Perm.append_right c (List.Perm.append_left a hb))
  exact h1.trans (h2.trans h3)

private theorem perm_take_remote {α : Type} {a b d : List α} :
    (a ++ b ++ d ++ []).Perm (a ++ b ++ [] ++ d) := by
  simp

private theorem mem_range'_one {s n x : Nat} :
    x ∈ List.range' s n ↔ s ≤ x ∧ x < s + n := by
  rw [List.mem_range']; constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - s, by omega, by omega⟩

end ListHelpers

section Model

abbrev ThreadId := Nat   -- 0 = abandoned / unowned
abbrev HeapId   := Nat
abbrev SegId    := Nat
abbrev PageId   := Nat
abbrev BinId    := Nat
abbrev BlockIdx := Nat

/-- Arbitrary system configuration: unbounded threads, heaps, segments, pages, block capacities. -/
structure Config where
  segOf : PageId → SegId
  segPages : SegId → List PageId
  segPages_nodup : ∀ seg, (segPages seg).Nodup
  mem_segPages_iff : ∀ seg p, p ∈ segPages seg ↔ segOf p = seg
  binCap : PageId → BinId → Nat
  binCap_pos : ∀ p bin, 0 < binCap p bin

/-- Protocol variant for positive-control comparison:
    - `noClaimGuard`: `sweep_heap` frees when `used == tf_count(w)` WITHOUT checking `TF_CLAIMED == 0`
    - `fixed`: commit `75cce172b` (`w & TF_CLAIMED == 0` checked before `free_page`) -/
inductive PackedMode where
  | noClaimGuard
  | fixed
deriving DecidableEq, Repr

/-- Fine-grained thread program counter for every concurrent atomic boundary in `75cce172b`. -/
inductive PC where
  | idle
  -- `free_remote` (L967–1011):
  | frPreCas (p : PageId) (b : BlockIdx) (origH : HeapId)
  | frReadHeap (p : PageId) (origH : HeapId)
  | frPushRemotePage (p : PageId) (h : HeapId) (origH : HeapId)
  | frNullHeapFault (p : PageId) (origH : HeapId)
  -- `free_local_slow` between `used -= 1` and `fetch_and(!TF_FULL)` (L929–951):
  | unfullWait (h : HeapId) (p : PageId)
  -- `drain_remote_pages` between `swap(remote_pages)` and clearing `TF_FLAGS` per page (L776–783):
  | drainLoop (h : HeapId) (todo : List PageId)
deriving DecidableEq, Repr

/-- Per-page state in `75cce172b`:
    concrete fields (`assigned`, `purged`, `restPurged`, `bin`, `cap`, `bump`, `free`, `threadFree`, `used`,
    `tfFull`, `tfClaimed`, `inFull`, `inBinQueue`) + ghost tracking (`live`, `preCas`).
    Note: `remote_busy`, `in_remote`, and atomic `in_full` are ALL gone — replaced by the two
    flags `tfFull` (`TF_FULL`) and `tfClaimed` (`TF_CLAIMED`) inside `thread_free`! -/
structure PageState where
  assigned   : Bool
  purged     : Bool
  restPurged : Bool           -- owner-only `Page::rest_purged`: what lies behind `bump` was given back
  bin        : BinId
  cap        : Nat
  bump       : Nat
  free       : List BlockIdx
  threadFree : List BlockIdx
  used       : Nat
  tfFull     : Bool           -- bit 0 (`TF_FULL`) of `Page::thread_free`
  tfClaimed  : Bool           -- bit 1 (`TF_CLAIMED`) of `Page::thread_free`
  inFull     : Bool           -- owner-only `Page::in_full`
  inBinQueue : Bool           -- ghost: `pg` is linked in its heap's bin queue
  live       : List BlockIdx  -- ghost: blocks held by mutators
  preCas     : List (ThreadId × BlockIdx) -- ghost: blocks in `free_remote` before CAS succeeds
deriving DecidableEq, Repr

def PageState.init : PageState :=
  { assigned := false, purged := false, restPurged := false, bin := 0, cap := 0, bump := 0,
    free := [], threadFree := [], used := 0,
    tfFull := false, tfClaimed := false, inFull := false, inBinQueue := false,
    live := [], preCas := [] }

def PageState.carved (pg : PageState) : List BlockIdx :=
  pg.live ++ pg.preCas.map Prod.snd ++ pg.free ++ pg.threadFree

structure SegState where
  mapped     : Bool
  registered : Bool
  owner      : ThreadId
  heap       : Option HeapId
deriving DecidableEq, Repr

def SegState.init : SegState :=
  { mapped := false, registered := false, owner := 0, heap := none }

structure HeapState where
  allocated   : Bool
  tid         : ThreadId
  segments    : List SegId
  remotePages : List PageId
deriving DecidableEq, Repr

def HeapState.init : HeapState :=
  { allocated := false, tid := 0, segments := [], remotePages := [] }

structure State where
  heaps          : HeapId → HeapState
  segs           : SegId → SegState
  pages          : PageId → PageState
  pc             : ThreadId → PC
  abandonedHeaps : List HeapId
  segmentPool    : List SegId
  registry       : List SegId

def State.init : State :=
  { heaps := fun _ => HeapState.init
    segs := fun _ => SegState.init
    pages := fun _ => PageState.init
    pc := fun _ => .idle
    abandonedHeaps := []
    segmentPool := []
    registry := [] }

/-- The heap `h` is the thread `t`'s: it has the thread's number. (A thread may have several: `alloc.rs` gives it one for what it does now, and one for what stays as long as the process,
    `for_the_process`. Of which of them a block comes is no matter here.) -/
def State.owns (s : State) (t : ThreadId) (h : HeapId) : Prop :=
  t ≠ 0 ∧ (s.heaps h).allocated = true ∧ (s.heaps h).tid = t

def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (k x : α) (v : β)
    (hne : x ≠ k) : upd f k v x = f x := by simp [upd, hne]

/-- Exact model of `free_page` (L646–666): zeroes `assigned`, `thread_free` (list + both flags),
    `used`, `free`, `bump`, `inFull`, `inBinQueue`, and ghost lists. -/
def doFreePage (pg : PageState) : PageState :=
  { pg with
    assigned := false, cap := 0, bump := 0, free := [], threadFree := [], used := 0,
    tfFull := false, tfClaimed := false, inFull := false, inBinQueue := false,
    live := [], preCas := [] }

/-- Exact model of `take_remote` (L726–744): called only when `pg.free = []` and `pg.threadFree ≠ []`;
    atomically transfers the whole remote list to `pg.free` and subtracts `threadFree.length` from
    `pg.used`, leaving `tfFull` and `tfClaimed` untouched. -/
def doTakeRemote (pg : PageState) : PageState :=
  { pg with
    free := pg.threadFree
    threadFree := []
    used := pg.used - pg.threadFree.length }

/-- How many of the first `n` blocks are up to the last one of them that `inUse` has, and it. -/
def upToLast (inUse : List BlockIdx) : Nat → Nat
  | 0 => 0
  | n + 1 => if n ∈ inUse then n + 1 else upToLast inUse n

/-- The blocks of a page that are on no list: handed out, or a thread is about to give them back. -/
def PageState.inUse (pg : PageState) : List BlockIdx := pg.live ++ pg.preCas.map Prod.snd

/-- Exact model of `settles`, with what other threads gave back among the free blocks from here on (as in `doTakeRemote`): only the first `n` blocks count as ever used, and the free ones
    among them are the page's list, as they lie. Where that's fewer than before, the memory of the others goes back. -/
def doSettle (n : Nat) (pg : PageState) : PageState :=
  { pg with
    free := (List.range n).filter (fun b => b ∉ pg.inUse)
    threadFree := []
    used := pg.used - pg.threadFree.length
    bump := n
    restPurged := pg.restPurged || decide (n < pg.bump) }

/-! Named state-update helpers (linear DAG for fast reduction on positive-control traces). -/

def stCreateHeap (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { allocated := true, tid := t, segments := [], remotePages := [] } }

def stAbandonHeap (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with tid := 0 }
    segs := fun seg =>
      if (s.segs seg).heap = some h then { (s.segs seg) with owner := 0 } else s.segs seg
    abandonedHeaps := h :: s.abandonedHeaps }

def stAdoptHeap (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with tid := t }
    segs := fun seg =>
      if (s.segs seg).heap = some h then { (s.segs seg) with owner := t } else s.segs seg
    abandonedHeaps := s.abandonedHeaps.erase h }

def stAllocFreshSegment (t : ThreadId) (h : HeapId) (seg : SegId) (s : State) : State :=
  { s with
    segs := upd s.segs seg { mapped := true, registered := true, owner := t, heap := some h }
    heaps := upd s.heaps h { (s.heaps h) with segments := seg :: (s.heaps h).segments }
    registry := seg :: s.registry }

def stTakeSegmentFromPool (t : ThreadId) (h : HeapId) (seg : SegId) (s : State) : State :=
  { s with
    segs := upd s.segs seg { (s.segs seg) with owner := t, heap := some h }
    heaps := upd s.heaps h { (s.heaps h) with segments := seg :: (s.heaps h).segments }
    segmentPool := s.segmentPool.erase seg }

def stPoolEmptySegment (h : HeapId) (seg : SegId) (s : State) : State :=
  { s with
    segs := upd s.segs seg { (s.segs seg) with owner := 0, heap := none }
    heaps := upd s.heaps h { (s.heaps h) with segments := (s.heaps h).segments.erase seg }
    segmentPool := seg :: s.segmentPool }

def stPurgePage (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p { (s.pages p) with purged := true } }

def stPurgePooledSegment (cfg : Config) (seg : SegId) (s : State) : State :=
  { s with
    pages := fun p =>
      if cfg.segOf p = seg then { (s.pages p) with purged := true } else s.pages p }

def stAllocPage (cfg : Config) (p : PageId) (bin : BinId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        assigned := true, purged := false, restPurged := false, bin := bin, cap := cfg.binCap p bin,
        bump := 0, free := [], threadFree := [], used := 0,
        tfFull := false, tfClaimed := false, inFull := false, inBinQueue := true,
        live := [], preCas := [] } }

def stExtendFree (p : PageId) (k : Nat) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := List.range' (s.pages p).bump k
        restPurged := false
        bump := (s.pages p).bump + k } }

def stAllocFast (p : PageId) (b : BlockIdx) (bs : List BlockIdx) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := bs, used := (s.pages p).used + 1, live := b :: (s.pages p).live } }

def stTakeRemote (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p (doTakeRemote (s.pages p)) }

def stSettle (p : PageId) (n : Nat) (s : State) : State :=
  { s with pages := upd s.pages p (doSettle n (s.pages p)) }

def stMarkFullWin (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with tfFull := true, inFull := true, inBinQueue := false } }

def stFreeLocalNotFull (p : PageId) (b : BlockIdx) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := b :: (s.pages p).free, used := (s.pages p).used - 1,
        live := (s.pages p).live.erase b } }

def stFreeLocalFullStart (t : ThreadId) (h : HeapId) (p : PageId) (b : BlockIdx) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := b :: (s.pages p).free, used := (s.pages p).used - 1,
        live := (s.pages p).live.erase b }
    pc := upd s.pc t (.unfullWait h p) }

def stUnfullClearWin (t : ThreadId) (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with tfFull := false, inFull := false, inBinQueue := true }
    pc := upd s.pc t .idle }

def stUnfullAlreadyClaimed (t : ThreadId) (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p { (s.pages p) with tfFull := false }
    pc := upd s.pc t .idle }

def stSweepUnfullWin (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with tfFull := false, inFull := false, inBinQueue := true } }

def stSweepUnfullClaimed (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p { (s.pages p) with tfFull := false } }

def stReclaimPage (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p (doFreePage (s.pages p)) }

def stDrainStart (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with remotePages := [] }
    pc := upd s.pc t (.drainLoop h (s.heaps h).remotePages) }

def stDrainStep (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with tfFull := false, tfClaimed := false, inFull := false, inBinQueue := true }
    pc := upd s.pc t (.drainLoop h rest) }

def stDrainDone (t : ThreadId) (s : State) : State :=
  { s with pc := upd s.pc t .idle }

def stFrStart (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        live := (s.pages p).live.erase b
        preCas := (t, b) :: (s.pages p).preCas }
    pc := upd s.pc t (.frPreCas p b origH) }

def stFrCasNoClaim (t : ThreadId) (p : PageId) (b : BlockIdx) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        threadFree := b :: (s.pages p).threadFree
        preCas := (s.pages p).preCas.erase (t, b) }
    pc := upd s.pc t .idle }

def stFrCasClaim (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        threadFree := b :: (s.pages p).threadFree
        tfClaimed := true
        preCas := (s.pages p).preCas.erase (t, b) }
    pc := upd s.pc t (.frReadHeap p origH) }

def stFrReadHeap (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frPushRemotePage p h origH) }

def stFrReadHeapNull (t : ThreadId) (p : PageId) (origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frNullHeapFault p origH) }

def stFrPushRemote (t : ThreadId) (p : PageId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with remotePages := p :: (s.heaps h).remotePages }
    pc := upd s.pc t .idle }

/-- Concurrent transition relation of `75cce172b`'s packed `thread_free` allocator protocol. -/
inductive Step (cfg : Config) (mode : PackedMode) : State → State → Prop where
  | createHeap (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle)
      (hunalloc : (s.heaps h).allocated = false) :
      Step cfg mode s (stCreateHeap t h s)

  | abandonHeap (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h) :
      Step cfg mode s (stAbandonHeap h s)

  | adoptHeap (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle)
      (hab : h ∈ s.abandonedHeaps) :
      Step cfg mode s (stAdoptHeap t h s)

  | allocFreshSegment (t : ThreadId) (h : HeapId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hunmapped : (s.segs seg).mapped = false) :
      Step cfg mode s (stAllocFreshSegment t h seg s)

  | takeSegmentFromPool (t : ThreadId) (h : HeapId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hpool : seg ∈ s.segmentPool) :
      Step cfg mode s (stTakeSegmentFromPool t h seg s)

  | poolEmptySegment (t : ThreadId) (h : HeapId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs seg).heap = some h)
      (hempty : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false) :
      Step cfg mode s (stPoolEmptySegment h seg s)

  | purgePage (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hunassigned : (s.pages p).assigned = false) :
      Step cfg mode s (stPurgePage p s)

  | purgePooledSegment (t : ThreadId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hpool : seg ∈ s.segmentPool) :
      Step cfg mode s (stPurgePooledSegment cfg seg s)

  | allocPage (t : ThreadId) (h : HeapId) (p : PageId) (bin : BinId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hunassigned : (s.pages p).assigned = false) :
      Step cfg mode s (stAllocPage cfg p bin s)

  | extendFree (t : ThreadId) (h : HeapId) (p : PageId) (k : Nat) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hqueue : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = [])
      (hkpos : 0 < k) (hkle : (s.pages p).bump + k ≤ (s.pages p).cap) :
      Step cfg mode s (stExtendFree p k s)

  | allocFast (t : ThreadId) (h : HeapId) (p : PageId) (b : BlockIdx) (bs : List BlockIdx) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hqueue : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = b :: bs) :
      Step cfg mode s (stAllocFast p b bs s)

  -- `take_remote` (L726–744): called only from `alloc_slow` on a queued page with `free == null`!
  | takeRemote (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hqueue : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = []) (htf : (s.pages p).threadFree ≠ []) :
      Step cfg mode s (stTakeRemote p s)

  -- `settles`, of a page in its bin's queue: what lies behind its last block in use goes back to the system, or, where that's less than a page of the system's, nothing.
  | settle (t : ThreadId) (h : HeapId) (p : PageId) (n : Nat) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hqueue : (s.pages p).inBinQueue = true)
      (hn : n = upToLast (s.pages p).inUse (s.pages p).bump ∨ n = (s.pages p).bump) :
      Step cfg mode s (stSettle p n s)

  -- `alloc_slow` mark_full CAS succeeds (L815–823): `free == null ∧ bump == cap ∧ tf_count == 0`!
  | markFullWin (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hqueue : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = []) (hbump : (s.pages p).bump = (s.pages p).cap)
      (htfEmpty : (s.pages p).threadFree = []) :
      Step cfg mode s (stMarkFullWin p s)

  -- `free_block_now` local fast path (L925–931) when `in_full == false`
  | freeLocalNotFull (t : ThreadId) (h : HeapId) (p : PageId) (b : BlockIdx) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h) (hsegOwn : (s.segs (cfg.segOf p)).owner = t)
      (hass : (s.pages p).assigned = true) (hnotFull : (s.pages p).inFull = false)
      (hlive : b ∈ (s.pages p).live) :
      Step cfg mode s (stFreeLocalNotFull p b s)

  -- `free_block_now` local path when `in_full == true`: pushes locally, enters `free_local_slow` (L944–952)
  | freeLocalFullStart (t : ThreadId) (h : HeapId) (p : PageId) (b : BlockIdx) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h) (hsegOwn : (s.segs (cfg.segOf p)).owner = t)
      (hass : (s.pages p).assigned = true) (hfull : (s.pages p).inFull = true)
      (hlive : b ∈ (s.pages p).live) :
      Step cfg mode s (stFreeLocalFullStart t h p b s)

  -- `free_local_slow` L947–951: `fetch_and(!TF_FULL)` sees `old & TF_CLAIMED == 0`
  | unfullClearWin (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (hpc : s.pc t = .unfullWait h p) (hnclaim : (s.pages p).tfClaimed = false) :
      Step cfg mode s (stUnfullClearWin t p s)

  -- `free_local_slow` L947–951: `fetch_and(!TF_FULL)` sees `old & TF_CLAIMED != 0`
  | unfullAlreadyClaimed (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (hpc : s.pc t = .unfullWait h p) (hclaim : (s.pages p).tfClaimed = true) :
      Step cfg mode s (stUnfullAlreadyClaimed t p s)

  -- `sweep_heap` L1456–1464: full page with remote or local frees, `fetch_and(!TF_FULL)` sees `!claimed`
  | sweepUnfullWin (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hfull : (s.pages p).inFull = true)
      (hhasFree : (s.pages p).threadFree ≠ [] ∨ (s.pages p).free ≠ [])
      (hnclaim : (s.pages p).tfClaimed = false) :
      Step cfg mode s (stSweepUnfullWin p s)

  -- `sweep_heap` L1456–1464: `fetch_and(!TF_FULL)` sees `claimed`
  | sweepUnfullClaimed (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) (hfull : (s.pages p).inFull = true)
      (hhasFree : (s.pages p).threadFree ≠ [] ∨ (s.pages p).free ≠ [])
      (hclaim : (s.pages p).tfClaimed = true) :
      Step cfg mode s (stSweepUnfullClaimed p s)

  -- `sweep_heap` L1441–1455 & `free_local_slow` L955–962: reclaim empty page (`used == tf_count(w)`).
  -- In `.fixed`: guarded by `tfClaimed = false`. In `.noClaimGuard`: guard omitted (positive control).
  | reclaimPage (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hempty : (s.pages p).used = (s.pages p).threadFree.length)
      (hguard : mode = .fixed → (s.pages p).tfClaimed = false) :
      Step cfg mode s (stReclaimPage p s)

  -- `drain_remote_pages` (L772–785)
  | drainStart (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h) :
      Step cfg mode s (stDrainStart t h s)

  | drainStep (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State)
      (hpc : s.pc t = .drainLoop h (p :: rest)) :
      Step cfg mode s (stDrainStep t h p rest s)

  | drainDone (t : ThreadId) (h : HeapId) (s : State)
      (hpc : s.pc t = .drainLoop h []) :
      Step cfg mode s (stDrainDone t s)

  -- `free_remote` (L967–1011)
  | frStart (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle)
      (hseg : (s.segs (cfg.segOf p)).heap = some origH)
      (hnotOwn : (s.segs (cfg.segOf p)).owner ≠ t)
      (hass : (s.pages p).assigned = true)
      (hlive : b ∈ (s.pages p).live) :
      Step cfg mode s (stFrStart t p b origH s)

  -- `free_remote` CAS succeeds WITHOUT claiming (`!(tfFull && !tfClaimed)`): touches `pg` no more!
  | frCasNoClaim (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frPreCas p b origH)
      (hnoClaim : ((s.pages p).tfFull && !(s.pages p).tfClaimed) = false) :
      Step cfg mode s (stFrCasNoClaim t p b s)

  -- `free_remote` CAS succeeds AND claims (`tfFull && !tfClaimed`): sets `tfClaimed := true`!
  | frCasClaim (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frPreCas p b origH)
      (hfull : (s.pages p).tfFull = true) (hnclaim : (s.pages p).tfClaimed = false) :
      Step cfg mode s (stFrCasClaim t p b origH s)

  -- `free_remote` L995: reads `(*seg).heap`
  | frReadHeap (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State)
      (hpc : s.pc t = .frReadHeap p origH)
      (hseg : (s.segs (cfg.segOf p)).heap = some h) :
      Step cfg mode s (stFrReadHeap t p h origH s)

  | frReadHeapNull (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frReadHeap p origH)
      (hseg : (s.segs (cfg.segOf p)).heap = none) :
      Step cfg mode s (stFrReadHeapNull t p origH s)

  -- `free_remote` L996–1008: writes `(*pg).remote_next` & CASes `(*heap).remote_pages`
  | frPushRemote (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State)
      (hpc : s.pc t = .frPushRemotePage p h origH) :
      Step cfg mode s (stFrPushRemote t p h s)

inductive Reachable (cfg : Config) (mode : PackedMode) : State → Prop where
  | init : Reachable cfg mode State.init
  | step {s s' : State} : Reachable cfg mode s → Step cfg mode s s' → Reachable cfg mode s'

def pcPreCas (pc : PC) (p : PageId) (b : BlockIdx) : Prop :=
  match pc with
  | .frPreCas q b' _ => q = p ∧ b' = b
  | _ => False

def pcHoldsClaim (pc : PC) (p : PageId) : Prop :=
  match pc with
  | .frReadHeap q _ | .frPushRemotePage q _ _ => q = p
  | _ => False

def pcInFreeRemote (pc : PC) (p : PageId) : Prop :=
  match pc with
  | .frPreCas q _ _ | .frReadHeap q _ | .frPushRemotePage q _ _ => q = p
  | _ => False

def pcFreeRemoteOrigHeap (pc : PC) (p : PageId) (h : HeapId) : Prop :=
  match pc with
  | .frPreCas q _ oh | .frReadHeap q oh | .frPushRemotePage q _ oh => q = p ∧ oh = h
  | _ => False

def pcDrainTodo (pc : PC) (h : HeapId) : List PageId :=
  match pc with
  | .drainLoop h' todo => if h' = h then todo else []
  | _ => []

end Model

/-!
## Part 3: Positive-Control Counterexample (Why `TF_CLAIMED` Guard Is Essential)
-/

section PositiveControls

/-- Minimal 1-page-per-segment config for positive-control counterexamples. -/
def tinyCfg : Config where
  segOf := fun p => p
  segPages := fun seg => [seg]
  segPages_nodup := fun _ => by simp
  mem_segPages_iff := fun seg p => by simp [eq_comm]
  binCap := fun _ _ => 1
  binCap_pos := fun _ _ => by decide

/-- **Positive control 1 (Direct UAF when `TF_CLAIMED` guard is omitted):**
    Thread 1 creates heap 1, allocates segment 0 + page 0 (cap 1), allocates block 0, marks page 0
    full (`TF_FULL = true`). Thread 2 calls `free_remote` on block 0: its CAS pushes block 0 AND
    claims page 0 (`TF_CLAIMED = true`), pausing before reading `seg.heap`.
    Without the `TF_CLAIMED == 0` guard (`.noClaimGuard`), Thread 1's `sweep_heap` sees
    `used == tf_count == 1`, frees page 0, and pools segment 0 (`seg.heap = none`), causing
    Thread 2 to dereference `(*seg).heap == null` (`frNullHeapFault`)! -/
theorem bug_packed_without_claim_guard_uaf :
    ∃ s, Reachable tinyCfg .noClaimGuard s ∧
      (s.pages 0).assigned = false ∧ s.pc 2 = .frNullHeapFault 0 1 := by
  have r0 : Reachable tinyCfg .noClaimGuard State.init := .init
  have r1 := Reachable.step r0 (Step.createHeap 1 1 _ (by decide) rfl rfl)
  have r2 := Reachable.step r1 (Step.allocFreshSegment 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl)
  have r3 := Reachable.step r2 (Step.allocPage 1 1 0 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl)
  have r4 := Reachable.step r3 (Step.extendFree 1 1 0 1 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide))
  have r5 := Reachable.step r4 (Step.allocFast 1 1 0 0 [] _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl rfl)
  have r6 := Reachable.step r5 (Step.markFullWin 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl)
  have r7 := Reachable.step r6 (Step.frStart 2 0 0 1 _ (by decide) rfl rfl (by decide) rfl (by decide))
  have r8 := Reachable.step r7 (Step.frCasClaim 2 0 0 1 _ rfl rfl rfl)
  have r9 := Reachable.step r8 (Step.reclaimPage 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl (by intro h; cases h))
  have r10 := Reachable.step r9 (Step.poolEmptySegment 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl (fun p hp => by subst hp; rfl))
  have r11 := Reachable.step r10 (Step.frReadHeapNull 2 0 1 _ rfl rfl)
  exact ⟨_, r11, rfl, rfl⟩

/-- **Positive control 2 (Cross-heap double ownership when `TF_CLAIMED` guard is omitted):**
    Continuing from `r8` above: Thread 2 reads `seg.heap = some 1` (`frPushRemotePage 0 1 1`)
    and pauses before pushing page 0 onto `heap 1.remote_pages`. Without the `TF_CLAIMED == 0`
    guard, Thread 1 frees page 0 and pools segment 0, Thread 3 (heap 2) takes segment 0 from
    `SEGMENT_POOL` and assigns page 0 to heap 2 — and then Thread 2 pushes heap 2's LIVE page 0
    onto `heap 1.remote_pages`, which Thread 1 drains! -/
theorem bug_packed_without_claim_guard_cross_heap :
    ∃ s, Reachable tinyCfg .noClaimGuard s ∧
      (s.pages 0).assigned = true ∧
      (s.segs 0).heap = some 2 ∧
      s.pc 1 = .drainLoop 1 [0] := by
  have r0 : Reachable tinyCfg .noClaimGuard State.init := .init
  have r1 := Reachable.step r0 (Step.createHeap 1 1 _ (by decide) rfl rfl)
  have r2 := Reachable.step r1 (Step.createHeap 3 2 _ (by decide) rfl rfl)
  have r3 := Reachable.step r2 (Step.allocFreshSegment 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl)
  have r4 := Reachable.step r3 (Step.allocPage 1 1 0 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl)
  have r5 := Reachable.step r4 (Step.extendFree 1 1 0 1 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide))
  have r6 := Reachable.step r5 (Step.allocFast 1 1 0 0 [] _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl rfl)
  have r7 := Reachable.step r6 (Step.markFullWin 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl)
  have r8 := Reachable.step r7 (Step.frStart 2 0 0 1 _ (by decide) rfl rfl (by decide) rfl (by decide))
  have r9 := Reachable.step r8 (Step.frCasClaim 2 0 0 1 _ rfl rfl rfl)
  have r10 := Reachable.step r9 (Step.frReadHeap 2 0 1 1 _ rfl rfl)
  have r11 := Reachable.step r10 (Step.reclaimPage 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl rfl (by intro h; cases h))
  have r12 := Reachable.step r11 (Step.poolEmptySegment 1 1 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl (fun p hp => by subst hp; rfl))
  have r13 := Reachable.step r12 (Step.takeSegmentFromPool 3 2 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ (by decide))
  have r14 := Reachable.step r13 (Step.allocPage 3 2 0 0 _ (by decide) rfl ⟨by decide, rfl, rfl⟩ rfl rfl)
  have r15 := Reachable.step r14 (Step.frPushRemote 2 0 1 1 _ rfl)
  have r16 := Reachable.step r15 (Step.drainStart 1 1 _ (by decide) rfl ⟨by decide, rfl, rfl⟩)
  exact ⟨_, r16, rfl, rfl, rfl⟩

end PositiveControls

/-!
## Part 4: Inductive Invariant & Preservation Proofs (`PackedMode.fixed` = commit `75cce172b`)
-/

section InductiveInvariant

structure HeapInv (s : State) : Prop where
  unalloc_empty : ∀ h, (s.heaps h).allocated = false →
    (s.heaps h).tid = 0 ∧ (s.heaps h).segments = [] ∧ (s.heaps h).remotePages = []
  abandoned_nodup : s.abandonedHeaps.Nodup
  mem_abandoned_iff : ∀ h, h ∈ s.abandonedHeaps ↔
    (s.heaps h).allocated = true ∧ (s.heaps h).tid = 0

structure SegInv (cfg : Config) (s : State) : Prop where
  pool_nodup : s.segmentPool.Nodup
  mem_pool_iff : ∀ seg, seg ∈ s.segmentPool ↔
    (s.segs seg).mapped = true ∧ (s.segs seg).heap = none
  unmapped_zero : ∀ seg, (s.segs seg).mapped = false →
    (s.segs seg).registered = false ∧ (s.segs seg).owner = 0 ∧ (s.segs seg).heap = none
  unowned_empty : ∀ seg, (s.segs seg).heap = none →
    (s.segs seg).owner = 0 ∧ ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false
  owned_props : ∀ seg h, (s.segs seg).heap = some h →
    (s.segs seg).mapped = true ∧ (s.segs seg).registered = true ∧
    (s.heaps h).allocated = true ∧ (s.segs seg).owner = (s.heaps h).tid
  heap_segs_nodup : ∀ h, (s.heaps h).segments.Nodup
  mem_heap_segs_iff : ∀ h seg, seg ∈ (s.heaps h).segments ↔ (s.segs seg).heap = some h
  registry_nodup : s.registry.Nodup
  mem_registry_iff : ∀ seg, seg ∈ s.registry ↔ (s.segs seg).registered = true
  registered_iff_mapped : ∀ seg, (s.segs seg).registered = (s.segs seg).mapped

/-- Per-page block-conservation, bin-queue, AND packed-word flag coherence invariant:
    in particular `pg.inFull = (pg.tfFull || pg.tfClaimed)` proves **zero stranded full pages**! -/
structure PageBlockInv (cfg : Config) (s : State) : Prop where
  unassigned_zero : ∀ p, (s.pages p).assigned = false →
    (s.pages p).cap = 0 ∧ (s.pages p).bump = 0 ∧ (s.pages p).used = 0 ∧
    (s.pages p).free = [] ∧ (s.pages p).threadFree = [] ∧
    (s.pages p).live = [] ∧ (s.pages p).preCas = [] ∧
    (s.pages p).tfFull = false ∧ (s.pages p).tfClaimed = false ∧
    (s.pages p).inFull = false ∧ (s.pages p).inBinQueue = false
  assigned_props : ∀ p, (s.pages p).assigned = true →
    let pg := s.pages p
    pg.purged = false ∧
    pg.cap = cfg.binCap p pg.bin ∧
    pg.bump ≤ pg.cap ∧
    pg.inBinQueue = !pg.inFull ∧
    pg.inFull = (pg.tfFull || pg.tfClaimed) ∧
    pg.carved.Nodup ∧
    (∀ b, b ∈ pg.carved ↔ b < pg.bump) ∧
    pg.used = pg.live.length + pg.preCas.length + pg.threadFree.length ∧
    pg.used + pg.free.length = pg.bump

structure PreCasInv (s : State) : Prop where
  preCas_nodup : ∀ p, (s.pages p).preCas.Nodup
  mem_preCas_iff : ∀ p t b, (t, b) ∈ (s.pages p).preCas ↔ pcPreCas (s.pc t) p b

/-- Exact 3-way exclusive `TF_CLAIMED` token invariant (replaces `InRemoteInv` cleanly):
    `tfClaimed = true` iff `p` is in exactly one of `h.remotePages`, `drainLoop`'s `todo`,
    or a unique claiming thread in `frReadHeap` / `frPushRemotePage`. -/
structure ClaimInv (cfg : Config) (s : State) : Prop where
  remote_nodup : ∀ h, (s.heaps h).remotePages.Nodup
  mem_remote_props : ∀ h p, p ∈ (s.heaps h).remotePages →
    (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧ (s.pages p).tfClaimed = true
  drainLoop_props : ∀ t h todo, s.pc t = .drainLoop h todo →
    todo.Nodup ∧
    ∀ p ∈ todo, (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧
      (s.pages p).tfClaimed = true ∧ p ∉ (s.heaps h).remotePages
  claim_excl : ∀ t p, pcHoldsClaim (s.pc t) p →
    (s.pages p).tfClaimed = true ∧
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t' h, p ∉ pcDrainTodo (s.pc t') h) ∧
    (∀ t', pcHoldsClaim (s.pc t') p → t' = t)
  claimed_source : ∀ p, (s.pages p).tfClaimed = true →
    (∃ h, p ∈ (s.heaps h).remotePages) ∨
    (∃ t h, p ∈ pcDrainTodo (s.pc t) h) ∨
    (∃ t, pcHoldsClaim (s.pc t) p)

def pcOwnerProp (cfg : Config) (s : State) (t : ThreadId) : Prop :=
  match s.pc t with
  | .drainLoop h _ => s.owns t h
  | .unfullWait h p =>
    s.owns t h ∧ (s.segs (cfg.segOf p)).heap = some h ∧
    (s.pages p).assigned = true ∧ (s.pages p).inFull = true
  | _ => True

structure PcInv (cfg : Config) (s : State) : Prop where
  tid0_idle : s.pc 0 = .idle
  no_null_fault : ∀ t p h, s.pc t ≠ .frNullHeapFault p h
  fr_props : ∀ t p origH, pcFreeRemoteOrigHeap (s.pc t) p origH →
    t ≠ 0 ∧ (s.segs (cfg.segOf p)).heap = some origH ∧
    (s.segs (cfg.segOf p)).owner ≠ t ∧ (s.pages p).assigned = true
  push_heap_eq : ∀ t p h origH, s.pc t = .frPushRemotePage p h origH → h = origH
  owner_pc : ∀ t, pcOwnerProp cfg s t

structure Inv (cfg : Config) (s : State) : Prop where
  heap  : HeapInv s
  seg   : SegInv cfg s
  page  : PageBlockInv cfg s
  pcas  : PreCasInv s
  claim : ClaimInv cfg s
  pc    : PcInv cfg s

/-! ### Key Derived Lemmas -/

private theorem owner_unique {s : State}
    {t1 t2 h} (h1 : s.owns t1 h) (h2 : s.owns t2 h) : t1 = t2 := by
  rw [← h1.2.2, h2.2.2]

private theorem heap_owner_not_idle_contra {s : State}
    {t1 t2 h} (hown1 : s.owns t1 h) (hidle1 : s.pc t1 = .idle)
    (hown2 : s.owns t2 h) (hne : s.pc t2 ≠ .idle) : False := by
  have heq := owner_unique hown1 hown2
  rw [← heq] at hne; exact hne hidle1

private theorem page_assigned_has_heap {cfg : Config} {s : State} (I : Inv cfg s)
    {p : PageId} (ha : (s.pages p).assigned = true) :
    ∃ h, (s.segs (cfg.segOf p)).heap = some h := by
  cases hh : (s.segs (cfg.segOf p)).heap with
  | none =>
    have hna := (I.seg.unowned_empty (cfg.segOf p) hh).2 p rfl
    rw [ha] at hna; cases hna
  | some h => exact ⟨h, rfl⟩

/-- **Core quiescence lemma of `75cce172b`:**
    When `used = threadFree.length` AND `tfClaimed = false`, ZERO threads are in `free_remote`
    for `p`, `p` is on ZERO heaps' `remotePages`, and `p` is in ZERO `drainLoop` todos! -/
private theorem no_fr_when_quiescent {cfg : Config} {s : State} (I : Inv cfg s)
    {p : PageId} (ha : (s.pages p).assigned = true)
    (hempty : (s.pages p).used = (s.pages p).threadFree.length)
    (hnclaim : (s.pages p).tfClaimed = false) :
    (∀ t, ¬pcInFreeRemote (s.pc t) p) ∧
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t h, p ∉ pcDrainTodo (s.pc t) h) := by
  have hp := I.page.assigned_props p ha
  have hpc_nil : (s.pages p).preCas = [] := by
    cases hpc : (s.pages p).preCas with
    | nil => rfl
    | cons _ _ =>
      have hu := hp.2.2.2.2.2.2.2.1
      rw [hpc, List.length_cons] at hu; omega
  refine ⟨fun t hfr => ?_, fun h hm => ?_, fun t h hm => ?_⟩
  · cases hpct : s.pc t with
    | frPreCas q b _ =>
      simp only [pcInFreeRemote, hpct] at hfr; subst hfr
      have hm := (I.pcas.mem_preCas_iff q t b).mpr (by simp [pcPreCas, hpct])
      rw [hpc_nil] at hm; cases hm
    | frReadHeap q _ =>
      simp only [pcInFreeRemote, hpct] at hfr; subst hfr
      have hc := (I.claim.claim_excl t q (by simp [pcHoldsClaim, hpct])).1
      rw [hnclaim] at hc; cases hc
    | frPushRemotePage q _ _ =>
      simp only [pcInFreeRemote, hpct] at hfr; subst hfr
      have hc := (I.claim.claim_excl t q (by simp [pcHoldsClaim, hpct])).1
      rw [hnclaim] at hc; cases hc
    | _ => simp [pcInFreeRemote, hpct] at hfr
  · have hc := (I.claim.mem_remote_props h p hm).2.2
    rw [hnclaim] at hc; cases hc
  · cases hpct : s.pc t with
    | drainLoop h' todo =>
      simp only [pcDrainTodo, hpct] at hm
      by_cases heq : h' = h
      · subst heq; simp only [↓reduceIte] at hm
        have hc := ((I.claim.drainLoop_props t h' todo hpct).2 p hm).2.2.1
        rw [hnclaim] at hc; cases hc
      · simp only [heq, ↓reduceIte] at hm; cases hm
    | _ => simp [pcDrainTodo, hpct] at hm

private theorem no_claim_when_false {cfg : Config} {s : State} (I : Inv cfg s)
    {p : PageId} (hnclaim : (s.pages p).tfClaimed = false) :
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t h, p ∉ pcDrainTodo (s.pc t) h) ∧
    (∀ t, ¬pcHoldsClaim (s.pc t) p) := by
  refine ⟨fun h hm => ?_, fun t h hm => ?_, fun t htok => ?_⟩
  · have := (I.claim.mem_remote_props h p hm).2.2; rw [hnclaim] at this; cases this
  · cases hpct : s.pc t with
    | drainLoop h' todo =>
      simp only [pcDrainTodo, hpct] at hm
      by_cases heq : h' = h
      · subst heq; simp only [↓reduceIte] at hm
        have := ((I.claim.drainLoop_props t h' todo hpct).2 p hm).2.2.1
        rw [hnclaim] at this; cases this
      · simp only [heq, ↓reduceIte] at hm; cases hm
    | _ => simp [pcDrainTodo, hpct] at hm
  · have := (I.claim.claim_excl t p htok).1; rw [hnclaim] at this; cases this

private theorem page_unassigned_quiescent {cfg : Config} {s : State} (I : Inv cfg s)
    {p : PageId} (hna : (s.pages p).assigned = false) :
    (∀ t, ¬pcInFreeRemote (s.pc t) p) ∧
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t h, p ∉ pcDrainTodo (s.pc t) h) := by
  have hu := I.page.unassigned_zero p hna
  have ⟨h1, h2, _⟩ := no_claim_when_false I hu.2.2.2.2.2.2.2.2.1
  refine ⟨fun t hfr => ?_, h1, h2⟩
  cases hpct : s.pc t with
  | frPreCas q b oh =>
    simp only [pcInFreeRemote, hpct] at hfr; subst hfr
    have ha := (I.pc.fr_props t q oh (by simp [pcFreeRemoteOrigHeap, hpct])).2.2.2
    rw [hna] at ha; cases ha
  | frReadHeap q oh =>
    simp only [pcInFreeRemote, hpct] at hfr; subst hfr
    have ha := (I.pc.fr_props t q oh (by simp [pcFreeRemoteOrigHeap, hpct])).2.2.2
    rw [hna] at ha; cases ha
  | frPushRemotePage q h oh =>
    simp only [pcInFreeRemote, hpct] at hfr; subst hfr
    have ha := (I.pc.fr_props t q oh (by simp [pcFreeRemoteOrigHeap, hpct])).2.2.2
    rw [hna] at ha; cases ha
  | _ => simp [pcInFreeRemote, hpct] at hfr

/-! ### Base Case (`State.init`) -/

theorem inv_init (cfg : Config) : Inv cfg State.init where
  heap :=
    { unalloc_empty := fun _ _ => ⟨rfl, rfl, rfl⟩
      abandoned_nodup := List.nodup_nil
      mem_abandoned_iff := fun _ => by simp [State.init, HeapState.init] }
  seg :=
    { pool_nodup := List.nodup_nil
      mem_pool_iff := fun _ => by simp [State.init, SegState.init]
      unmapped_zero := fun _ _ => ⟨rfl, rfl, rfl⟩
      unowned_empty := fun _ _ => ⟨rfl, fun _ _ => rfl⟩
      owned_props := fun _ _ h => by cases h
      heap_segs_nodup := fun _ => List.nodup_nil
      mem_heap_segs_iff := fun _ _ => by simp [State.init, HeapState.init, SegState.init]
      registry_nodup := List.nodup_nil
      mem_registry_iff := fun _ => by simp [State.init, SegState.init]
      registered_iff_mapped := fun _ => rfl }
  page :=
    { unassigned_zero := fun _ _ =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      assigned_props := fun _ h => by cases h }
  pcas :=
    { preCas_nodup := fun _ => List.nodup_nil
      mem_preCas_iff := fun _ _ _ => by simp [State.init, PageState.init, pcPreCas] }
  claim :=
    { remote_nodup := fun _ => List.nodup_nil
      mem_remote_props := fun _ _ h => by cases h
      drainLoop_props := fun _ _ _ h => by cases h
      claim_excl := fun _ _ h => by cases h
      claimed_source := fun _ h => by cases h }
  pc :=
    { tid0_idle := rfl
      no_null_fault := fun _ _ _ h => by cases h
      fr_props := fun _ _ _ h => by cases h
      push_heap_eq := fun _ _ _ _ h => by cases h
      owner_pc := fun _ => trivial }

/-! ### Transport & Factoring Helpers -/

/-- A step at one heap leaves it as it is whose another one is. -/
private theorem owns_other {s s' : State} {t h h' v} (o : s.owns t h') (hne : h' ≠ h)
    (hh : s'.heaps = upd s.heaps h v) : s'.owns t h' := by
  simpa only [State.owns, hh, upd_other _ _ _ _ hne] using o

/-- And a step at the heap's lists alone leaves it as it is whose it is. -/
private theorem owns_lists {s s' : State} {t h h'} {v : HeapState} (o : s.owns t h')
    (hh : s'.heaps = upd s.heaps h v) (ha : v.allocated = (s.heaps h).allocated)
    (ht : v.tid = (s.heaps h).tid) : s'.owns t h' := by
  by_cases e : h' = h
  · subst e; simpa only [State.owns, hh, upd_same, ha, ht] using o
  · exact owns_other o e hh

private theorem heapInv_copy {s s' : State} (H : HeapInv s)
    (hh : s'.heaps = s.heaps)
    (hab : s'.abandonedHeaps = s.abandonedHeaps) : HeapInv s' where
  unalloc_empty := by rw [hh]; exact H.unalloc_empty
  abandoned_nodup := by rw [hab]; exact H.abandoned_nodup
  mem_abandoned_iff := by rw [hh, hab]; exact H.mem_abandoned_iff

private theorem pageBlockInv_copy {cfg : Config} {s s' : State} (P : PageBlockInv cfg s)
    (hp : s'.pages = s.pages) : PageBlockInv cfg s' where
  unassigned_zero := by rw [hp]; exact P.unassigned_zero
  assigned_props := by rw [hp]; exact P.assigned_props

private theorem preCasInv_copy {s s' : State} (B : PreCasInv s)
    (hp : s'.pages = s.pages) (hpc : s'.pc = s.pc) : PreCasInv s' where
  preCas_nodup := by rw [hp]; exact B.preCas_nodup
  mem_preCas_iff := by rw [hp, hpc]; exact B.mem_preCas_iff

private theorem segInv_copy {cfg : Config} {s s' : State} (S : SegInv cfg s)
    (hs : s'.segs = s.segs) (hh : s'.heaps = s.heaps) (hp : s'.pages = s.pages)
    (hpl : s'.segmentPool = s.segmentPool) (hr : s'.registry = s.registry) : SegInv cfg s' where
  pool_nodup := by rw [hpl]; exact S.pool_nodup
  mem_pool_iff := by rw [hs, hpl]; exact S.mem_pool_iff
  unmapped_zero := by rw [hs]; exact S.unmapped_zero
  unowned_empty := by rw [hs, hp]; exact S.unowned_empty
  owned_props := by rw [hs, hh]; exact S.owned_props
  heap_segs_nodup := by rw [hh]; exact S.heap_segs_nodup
  mem_heap_segs_iff := by rw [hs, hh]; exact S.mem_heap_segs_iff
  registry_nodup := by rw [hr]; exact S.registry_nodup
  mem_registry_iff := by rw [hs, hr]; exact S.mem_registry_iff
  registered_iff_mapped := by rw [hs]; exact S.registered_iff_mapped

/-- Master helper for ALL 8 idle-owner single-page transitions that leave `tfClaimed` and
    `preCas` unchanged and result in `pg'.assigned = true` (`allocPage`, `extendFree`,
    `allocFast`, `takeRemote`, `markFullWin`, `freeLocalNotFull`, `sweepUnfullWin`,
    `sweepUnfullClaimed`). -/
private theorem inv_of_idle_owner_page_update {cfg : Config} {s : State} (I : Inv cfg s)
    {t : ThreadId} {h : HeapId} {p : PageId} {pg' : PageState}
    (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h)
    (hass' : pg'.assigned = true)
    (hclaim_eq : pg'.tfClaimed = (s.pages p).tfClaimed)
    (hpc_eq : pg'.preCas = (s.pages p).preCas)
    (hpg'_ok : pg'.purged = false ∧ pg'.cap = cfg.binCap p pg'.bin ∧ pg'.bump ≤ pg'.cap ∧
      pg'.inBinQueue = !pg'.inFull ∧ pg'.inFull = (pg'.tfFull || pg'.tfClaimed) ∧
      pg'.carved.Nodup ∧ (∀ b, b ∈ pg'.carved ↔ b < pg'.bump) ∧
      pg'.used = pg'.live.length + pg'.preCas.length + pg'.threadFree.length ∧
      pg'.used + pg'.free.length = pg'.bump) :
    Inv cfg { s with pages := upd s.pages p pg' } := by
  have hno_unfull : ∀ t' h', s.pc t' ≠ .unfullWait h' p := by
    intro t' h' hp'
    have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
    have heq : h' = h := by rw [hseg] at hop; cases hop.2.1; rfl
    subst heq
    exact heap_owner_not_idle_contra hown hidle hop.1 (by rw [hp']; intro x; cases x)
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [upd_same, hass'] at hna
            · simp only [upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact hpg'_ok
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hpc_eq]; exact I.pcas.preCas_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hpc_eq]; exact I.pcas.mem_preCas_iff p t' b
            · simp only [upd_other _ _ _ _ hqp]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            have ⟨ha, hsh, hc⟩ := I.claim.mem_remote_props h' q hm
            by_cases hqp : q = p
            · rw [hqp] at hc ⊢; simp only [upd_same, hass', hclaim_eq]; exact ⟨trivial, hqp ▸ hsh, hc⟩
            · simp only [upd_other _ _ _ _ hqp]; exact ⟨ha, hsh, hc⟩
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            by_cases hqp : q = p
            · rw [hqp] at hc ⊢; simp only [upd_same, hass', hclaim_eq]; exact ⟨trivial, hqp ▸ hsh, hc, hqp ▸ hnr⟩
            · simp only [upd_other _ _ _ _ hqp]; exact ⟨ha, hsh, hc, hnr⟩
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨?_, h1, h2, h3⟩
            by_cases hqp : q = p
            · rw [hqp] at hc ⊢; simp only [upd_same, hclaim_eq]; exact hc
            · simp only [upd_other _ _ _ _ hqp]; exact hc
          claimed_source := fun q hc => by
            have hc' : (s.pages q).tfClaimed = true := by
              by_cases hqp : q = p
              · rw [hqp] at hc ⊢; simp only [upd_same, hclaim_eq] at hc; exact hc
              · simp only [upd_other _ _ _ _ hqp] at hc; exact hc
            exact I.claim.claimed_source q hc' }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
            refine ⟨h1, h2, h3, ?_⟩
            by_cases hqp : q = p
            · rw [hqp]; simp [upd_same, hass']
            · simp only [upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            unfold pcOwnerProp at hop ⊢
            cases hp' : s.pc t' with
            | unfullWait h' q =>
              simp only [hp'] at hop ⊢
              have hne : q ≠ p := fun heq => hno_unfull t' h' (heq ▸ hp')
              simp only [upd_other _ _ _ _ hne]; exact hop
            | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
            | _ => trivial } }

private theorem inv_of_purge_unassigned {cfg : Config} {s s' : State} (I : Inv cfg s)
    (hh : s'.heaps = s.heaps) (hs : s'.segs = s.segs)
    (hpc : s'.pc = s.pc) (hab : s'.abandonedHeaps = s.abandonedHeaps)
    (hpl : s'.segmentPool = s.segmentPool) (hr : s'.registry = s.registry)
    (hpages : ∀ q, s'.pages q = s.pages q ∨
      ((s.pages q).assigned = false ∧ s'.pages q = { (s.pages q) with purged := true })) :
    Inv cfg s' := by
  have hass_eq : ∀ q, (s'.pages q).assigned = (s.pages q).assigned := fun q => by
    rcases hpages q with h1 | ⟨_, h2⟩
    · rw [h1]
    · rw [h2]
  have hclaim_eq : ∀ q, (s'.pages q).tfClaimed = (s.pages q).tfClaimed := fun q => by
    rcases hpages q with h1 | ⟨_, h2⟩
    · rw [h1]
    · rw [h2]
  have hpc_eq : ∀ q, (s'.pages q).preCas = (s.pages q).preCas := fun q => by
    rcases hpages q with h1 | ⟨_, h2⟩
    · rw [h1]
    · rw [h2]
  have hif_eq : ∀ q, (s'.pages q).inFull = (s.pages q).inFull := fun q => by
    rcases hpages q with h1 | ⟨_, h2⟩
    · rw [h1]
    · rw [h2]
  refine
    { heap := heapInv_copy I.heap hh hab
      seg :=
        { pool_nodup := by rw [hpl]; exact I.seg.pool_nodup
          mem_pool_iff := by rw [hs, hpl]; exact I.seg.mem_pool_iff
          unmapped_zero := by rw [hs]; exact I.seg.unmapped_zero
          unowned_empty := fun seg hnone => by
            rw [hs] at hnone ⊢
            exact ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by rw [hass_eq]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := by rw [hs, hh]; exact I.seg.owned_props
          heap_segs_nodup := by rw [hh]; exact I.seg.heap_segs_nodup
          mem_heap_segs_iff := by rw [hs, hh]; exact I.seg.mem_heap_segs_iff
          registry_nodup := by rw [hr]; exact I.seg.registry_nodup
          mem_registry_iff := by rw [hs, hr]; exact I.seg.mem_registry_iff
          registered_iff_mapped := by rw [hs]; exact I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            rw [hass_eq] at hna
            rcases hpages q with h1 | ⟨_, h2⟩
            · rw [h1]; exact I.page.unassigned_zero q hna
            · rw [h2]; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            rw [hass_eq] at ha
            rcases hpages q with h1 | ⟨hna, _⟩
            · rw [h1]; exact I.page.assigned_props q ha
            · rw [hna] at ha; cases ha }
      pcas :=
        { preCas_nodup := fun q => by rw [hpc_eq]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t b => by rw [hpc_eq, hpc]; exact I.pcas.mem_preCas_iff q t b }
      claim :=
        { remote_nodup := by rw [hh]; exact I.claim.remote_nodup
          mem_remote_props := fun h q hm => by
            rw [hh] at hm; rw [hass_eq, hs, hclaim_eq]; exact I.claim.mem_remote_props h q hm
          drainLoop_props := fun t h td hp' => by
            rw [hpc] at hp'; have ⟨hnd, hall⟩ := I.claim.drainLoop_props t h td hp'
            exact ⟨hnd, fun q hq => by rw [hass_eq, hs, hclaim_eq, hh]; exact hall q hq⟩
          claim_excl := fun t q htok => by
            rw [hpc] at htok; rw [hclaim_eq, hh, hpc]; exact I.claim.claim_excl t q htok
          claimed_source := fun q hc => by
            rw [hclaim_eq] at hc; rw [hh, hpc]; exact I.claim.claimed_source q hc }
      pc :=
        { tid0_idle := by rw [hpc]; exact I.pc.tid0_idle
          no_null_fault := by rw [hpc]; exact I.pc.no_null_fault
          fr_props := fun t q oh hfr => by
            rw [hpc] at hfr; rw [hs, hass_eq]; exact I.pc.fr_props t q oh hfr
          push_heap_eq := by rw [hpc]; exact I.pc.push_heap_eq
          owner_pc := fun t => by
            have hop := I.pc.owner_pc t; unfold pcOwnerProp at hop ⊢; rw [hpc]
            cases hp' : s.pc t with
            | unfullWait h q => simp only [hp', State.owns] at hop ⊢; rw [hh, hs, hass_eq, hif_eq]; exact hop
            | drainLoop h td => simp only [hp', State.owns] at hop ⊢; rw [hh]; exact hop
            | _ => trivial } }

/-! ### Preservation Lemmas: Group 1 (Heap & Segment Lifecycle + Purge) -/

private theorem inv_createHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle)
    (hunalloc : (s.heaps h).allocated = false) :
    Inv cfg (stCreateHeap t h s) := by
  have ⟨_, hsegs_nil, hrem_nil⟩ := I.heap.unalloc_empty h hunalloc
  have hnot_ab : h ∉ s.abandonedHeaps := fun hm => by
    have := ((I.heap.mem_abandoned_iff h).mp hm).1; rw [hunalloc] at this; cases this
  have hnot_seg : ∀ seg, (s.segs seg).heap ≠ some h := fun seg hsh => by
    have := (I.seg.owned_props seg h hsh).2.2.1; rw [hunalloc] at this; cases this
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stCreateHeap, upd_same] at hua'
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hnot_ab, ht]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero, unowned_empty := I.seg.unowned_empty
          owned_props := fun seg h' hsh => by
            have hne : h' ≠ h := fun heq => hnot_seg seg (heq ▸ hsh)
            simp only [stCreateHeap, upd_other _ _ _ _ hne]; exact I.seg.owned_props seg h' hsh
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hnot_seg seg]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup, mem_registry_iff := I.seg.mem_registry_iff
          registered_iff_mapped := I.seg.registered_iff_mapped }
      page := pageBlockInv_copy I.page rfl
      pcas := preCasInv_copy I.pcas rfl rfl
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            by_cases hhh : h' = h
            · rw [hhh] at hm; simp [stCreateHeap, upd_same] at hm
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh] at hm; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            by_cases hhh : h' = h
            · rw [hhh] at hsh; exact absurd hsh (hnot_seg (cfg.segOf q))
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact ⟨ha, hsh, hc, hnr⟩
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨hc, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact h1 h'
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh, hrem_nil] at hm; cases hm
              · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := I.pc.fr_props, push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stCreateHeap, hidle]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              have hnew : ∀ {h'}, s.owns t' h' → (stCreateHeap t h s).owns t' h' := fun o =>
                owns_other o (fun heq => by have ha := o.2.1; rw [heq, hunalloc] at ha; cases ha) rfl
              simp only [stCreateHeap] at hnew ⊢
              cases hp' : s.pc t' with
              | unfullWait h' q => simp only [hp'] at hop ⊢; exact ⟨hnew hop.1, hop.2⟩
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hnew hop
              | _ => trivial } }

private theorem inv_abandonHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h) :
    Inv cfg (stAbandonHeap h s) := by
  have ⟨_, halloc, htid⟩ := hown
  have hnot_ab : h ∉ s.abandonedHeaps := fun hm => by
    have := ((I.heap.mem_abandoned_iff h).mp hm).2; rw [htid] at this; exact ht this
  have hseg_heap : ∀ seg, ((stAbandonHeap h s).segs seg).heap = (s.segs seg).heap := fun seg => by
    unfold stAbandonHeap; dsimp only; split <;> rfl
  have hseg_mapped : ∀ seg, ((stAbandonHeap h s).segs seg).mapped = (s.segs seg).mapped := fun seg => by
    unfold stAbandonHeap; dsimp only; split <;> rfl
  have hseg_reg : ∀ seg, ((stAbandonHeap h s).segs seg).registered = (s.segs seg).registered := fun seg => by
    unfold stAbandonHeap; dsimp only; split <;> rfl
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stAbandonHeap, upd_same, halloc] at hua'
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := List.nodup_cons.mpr ⟨hnot_ab, I.heap.abandoned_nodup⟩
          mem_abandoned_iff := fun h' => by
            simp only [stAbandonHeap, List.mem_cons]
            by_cases hhh : h' = h
            · rw [hhh]; simp [upd_same, halloc]
            · simp only [hhh, false_or, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup
          mem_pool_iff := fun seg => by rw [hseg_mapped, hseg_heap]; exact I.seg.mem_pool_iff seg
          unmapped_zero := fun seg hum => by
            rw [hseg_mapped] at hum
            have ⟨h1, h2, h3⟩ := I.seg.unmapped_zero seg hum
            refine ⟨by rw [hseg_reg]; exact h1, ?_, by rw [hseg_heap]; exact h3⟩
            unfold stAbandonHeap; dsimp only; simp [h3, h2]
          unowned_empty := fun seg hnone => by
            rw [hseg_heap] at hnone
            have ⟨h1, h2⟩ := I.seg.unowned_empty seg hnone
            exact ⟨by unfold stAbandonHeap; dsimp only; simp [hnone, h1], h2⟩
          owned_props := fun seg h' hsh => by
            rw [hseg_heap] at hsh
            have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg h' hsh
            refine ⟨by rw [hseg_mapped]; exact h1, by rw [hseg_reg]; exact h2, ?_, ?_⟩
            · by_cases hhh : h' = h
              · rw [hhh]; simp [stAbandonHeap, upd_same, halloc]
              · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact h3
            · by_cases hhh : h' = h
              · rw [hhh] at hsh ⊢; unfold stAbandonHeap; simp [hsh, upd_same]
              · unfold stAbandonHeap; dsimp only; simp [hsh, hhh, h4]
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact I.seg.heap_segs_nodup h
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            rw [hseg_heap]
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact I.seg.mem_heap_segs_iff h seg
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg => by rw [hseg_reg]; exact I.seg.mem_registry_iff seg
          registered_iff_mapped := fun seg => by rw [hseg_reg, hseg_mapped]; exact I.seg.registered_iff_mapped seg }
      page := pageBlockInv_copy I.page rfl
      pcas := preCasInv_copy I.pcas rfl rfl
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact I.claim.remote_nodup h
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            rw [hseg_heap]
            by_cases hhh : h' = h
            · rw [hhh] at hm ⊢; simp only [stAbandonHeap, upd_same] at hm; exact I.claim.mem_remote_props h q hm
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh] at hm; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            refine ⟨ha, by rw [hseg_heap]; exact hsh, hc, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stAbandonHeap, upd_same]; exact hnr
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨hc, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact h1 h
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact h1 h'
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stAbandonHeap, upd_same]; exact hm
              · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
            refine ⟨h1, by rw [hseg_heap]; exact h2, ?_, h4⟩
            unfold stAbandonHeap; dsimp only; split
            · exact Ne.symm h1
            · exact h3
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
            by_cases htt : t' = t
            · rw [htt]; simp [stAbandonHeap, hidle]
            · have hnot : ∀ {h'}, s.owns t' h' → (stAbandonHeap h s).owns t' h' := fun o =>
                owns_other o (fun heq => htt (owner_unique (heq ▸ o) hown)) rfl
              change match s.pc t' with
                | .drainLoop h' _ => (stAbandonHeap h s).owns t' h'
                | .unfullWait h' p =>
                  (stAbandonHeap h s).owns t' h' ∧
                  ((stAbandonHeap h s).segs (cfg.segOf p)).heap = some h' ∧
                  (s.pages p).assigned = true ∧ (s.pages p).inFull = true
                | _ => True
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop ⊢
                rw [hseg_heap]; exact ⟨hnot hop.1, hop.2⟩
              | drainLoop h' td =>
                simp only [hp'] at hop ⊢; exact hnot hop
              | _ => trivial } }

private theorem inv_adoptHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle)
    (hab : h ∈ s.abandonedHeaps) :
    Inv cfg (stAdoptHeap t h s) := by
  have ⟨halloc, htid0⟩ := (I.heap.mem_abandoned_iff h).mp hab
  have hseg_heap : ∀ seg, ((stAdoptHeap t h s).segs seg).heap = (s.segs seg).heap := fun seg => by
    unfold stAdoptHeap; dsimp only; split <;> rfl
  have hseg_mapped : ∀ seg, ((stAdoptHeap t h s).segs seg).mapped = (s.segs seg).mapped := fun seg => by
    unfold stAdoptHeap; dsimp only; split <;> rfl
  have hseg_reg : ∀ seg, ((stAdoptHeap t h s).segs seg).registered = (s.segs seg).registered := fun seg => by
    unfold stAdoptHeap; dsimp only; split <;> rfl
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stAdoptHeap, upd_same, halloc] at hua'
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup.erase h
          mem_abandoned_iff := fun h' => by
            simp only [stAdoptHeap]; rw [I.heap.abandoned_nodup.mem_erase_iff]
            by_cases hhh : h' = h
            · rw [hhh]; simp [upd_same, ht]
            · simp only [ne_eq, hhh, not_false_eq_true, true_and, upd_other _ _ _ _ hhh]
              exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup
          mem_pool_iff := fun seg => by rw [hseg_mapped, hseg_heap]; exact I.seg.mem_pool_iff seg
          unmapped_zero := fun seg hum => by
            rw [hseg_mapped] at hum
            have ⟨h1, h2, h3⟩ := I.seg.unmapped_zero seg hum
            exact ⟨by rw [hseg_reg]; exact h1, by unfold stAdoptHeap; dsimp only; simp [h3, h2], by rw [hseg_heap]; exact h3⟩
          unowned_empty := fun seg hnone' => by
            rw [hseg_heap] at hnone'
            have ⟨h1, h2⟩ := I.seg.unowned_empty seg hnone'
            exact ⟨by unfold stAdoptHeap; dsimp only; simp [hnone', h1], h2⟩
          owned_props := fun seg h' hsh => by
            rw [hseg_heap] at hsh
            have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg h' hsh
            refine ⟨by rw [hseg_mapped]; exact h1, by rw [hseg_reg]; exact h2, ?_, ?_⟩
            · by_cases hhh : h' = h
              · rw [hhh]; simp [stAdoptHeap, upd_same, halloc]
              · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact h3
            · by_cases hhh : h' = h
              · rw [hhh] at hsh ⊢; unfold stAdoptHeap; simp [hsh, upd_same]
              · unfold stAdoptHeap; dsimp only; simp [hsh, hhh, h4]
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact I.seg.heap_segs_nodup h
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            rw [hseg_heap]
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact I.seg.mem_heap_segs_iff h seg
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg => by rw [hseg_reg]; exact I.seg.mem_registry_iff seg
          registered_iff_mapped := fun seg => by rw [hseg_reg, hseg_mapped]; exact I.seg.registered_iff_mapped seg }
      page := pageBlockInv_copy I.page rfl
      pcas := preCasInv_copy I.pcas rfl rfl
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact I.claim.remote_nodup h
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            rw [hseg_heap]
            by_cases hhh : h' = h
            · rw [hhh] at hm ⊢; simp only [stAdoptHeap, upd_same] at hm; exact I.claim.mem_remote_props h q hm
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh] at hm; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            refine ⟨ha, by rw [hseg_heap]; exact hsh, hc, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stAdoptHeap, upd_same]; exact hnr
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨hc, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact h1 h
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact h1 h'
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stAdoptHeap, upd_same]; exact hm
              · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
            have hne_t : t' ≠ t := by
              intro heq; rw [heq] at hfr; simp [stAdoptHeap, hidle, pcFreeRemoteOrigHeap] at hfr
            refine ⟨h1, by rw [hseg_heap]; exact h2, ?_, h4⟩
            unfold stAdoptHeap; dsimp only; split
            · exact Ne.symm hne_t
            · exact h3
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stAdoptHeap, hidle]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              have hnot : ∀ {h'}, s.owns t' h' → (stAdoptHeap t h s).owns t' h' := fun o =>
                owns_other o (fun heq => by have hi := o.2.2; rw [heq, htid0] at hi; exact o.1 hi.symm) rfl
              change match s.pc t' with
                | .drainLoop h' _ => (stAdoptHeap t h s).owns t' h'
                | .unfullWait h' p =>
                  (stAdoptHeap t h s).owns t' h' ∧
                  ((stAdoptHeap t h s).segs (cfg.segOf p)).heap = some h' ∧
                  (s.pages p).assigned = true ∧ (s.pages p).inFull = true
                | _ => True
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop ⊢; rw [hseg_heap]; exact ⟨hnot hop.1, hop.2⟩
              | drainLoop h' td =>
                simp only [hp'] at hop ⊢; exact hnot hop
              | _ => trivial } }

private theorem inv_allocFreshSegment {cfg : Config} {s : State} (I : Inv cfg s)
    {t h seg} (hown : s.owns t h) (hunmapped : (s.segs seg).mapped = false) :
    Inv cfg (stAllocFreshSegment t h seg s) := by
  have ⟨_, halloc, htid⟩ := hown
  have ⟨hunreg, _, hnone⟩ := I.seg.unmapped_zero seg hunmapped
  have hnot_pool : seg ∉ s.segmentPool := fun hm => by
    have := ((I.seg.mem_pool_iff seg).mp hm).1; rw [hunmapped] at this; cases this
  have hnot_reg : seg ∉ s.registry := fun hm => by
    have := (I.seg.mem_registry_iff seg).mp hm; rw [hunreg] at this; cases this
  have hnot_hsegs : seg ∉ (s.heaps h).segments := fun hm => by
    have := (I.seg.mem_heap_segs_iff h seg).mp hm; rw [hnone] at this; cases this
  have hall_unass : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false :=
    (I.seg.unowned_empty seg hnone).2
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stAllocFreshSegment, upd_same, halloc] at hua'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup
          mem_pool_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stAllocFreshSegment, upd_same, hnot_pool]
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss]; exact I.seg.mem_pool_iff seg'
          unmapped_zero := fun seg' hum => by
            by_cases hss : seg' = seg
            · rw [hss] at hum; simp [stAllocFreshSegment, upd_same] at hum
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss] at hum ⊢; exact I.seg.unmapped_zero seg' hum
          unowned_empty := fun seg' hnone' => by
            by_cases hss : seg' = seg
            · rw [hss] at hnone'; simp [stAllocFreshSegment, upd_same] at hnone'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss] at hnone' ⊢; exact I.seg.unowned_empty seg' hnone'
          owned_props := fun seg' h' hsh => by
            by_cases hss : seg' = seg
            · rw [hss] at hsh ⊢; simp only [stAllocFreshSegment, upd_same, Option.some.injEq] at hsh
              subst hsh; simp [stAllocFreshSegment, upd_same, halloc, htid]
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss] at hsh ⊢
              have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg' h' hsh
              by_cases hhh : h' = h
              · rw [hhh] at h3 h4 ⊢; simp only [upd_same]; exact ⟨h1, h2, h3, h4⟩
              · simp only [upd_other _ _ _ _ hhh]; exact ⟨h1, h2, h3, h4⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]
              exact List.nodup_cons.mpr ⟨hnot_hsegs, I.seg.heap_segs_nodup h⟩
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same, List.mem_cons]
              by_cases hss : seg' = seg
              · rw [hss]; simp [upd_same]
              · simp only [hss, false_or, upd_other _ _ _ _ hss]; exact I.seg.mem_heap_segs_iff h seg'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]
              by_cases hss : seg' = seg
              · rw [hss]; simp [upd_same, Ne.symm hhh]
                intro hm; have := (I.seg.mem_heap_segs_iff h' seg).mp hm; rw [hnone] at this; cases this
              · simp only [upd_other _ _ _ _ hss]; exact I.seg.mem_heap_segs_iff h' seg'
          registry_nodup := List.nodup_cons.mpr ⟨hnot_reg, I.seg.registry_nodup⟩
          mem_registry_iff := fun seg' => by
            simp only [stAllocFreshSegment, List.mem_cons]
            by_cases hss : seg' = seg
            · rw [hss]; simp [upd_same]
            · simp only [hss, false_or, upd_other _ _ _ _ hss]; exact I.seg.mem_registry_iff seg'
          registered_iff_mapped := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stAllocFreshSegment, upd_same]
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss]; exact I.seg.registered_iff_mapped seg' }
      page := pageBlockInv_copy I.page rfl
      pcas := preCasInv_copy I.pcas rfl rfl
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]; exact I.claim.remote_nodup h
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            have hm' : q ∈ (s.heaps h').remotePages := by
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simpa [stAllocFreshSegment, upd_same] using hm
              · simpa [stAllocFreshSegment, upd_other _ _ _ _ hhh] using hm
            have ⟨ha, hsh, hc⟩ := I.claim.mem_remote_props h' q hm'
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at ha; cases ha
            simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact ⟨ha, hsh, hc⟩
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at ha; cases ha
            refine ⟨ha, by simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact hsh, hc, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stAllocFreshSegment, upd_same]; exact hnr
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨hc, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]; exact h1 h
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact h1 h'
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stAllocFreshSegment, upd_same]; exact hm
              · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at h4; cases h4
            simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact ⟨h1, h2, h3, h4⟩
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
            simp only [stAllocFreshSegment]
            cases hp' : s.pc t' with
            | unfullWait h' q =>
              simp only [hp'] at hop ⊢
              have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at hop; cases hop.2.2.1
              simp only [upd_other _ _ _ _ hne]; exact ⟨owns_lists hop.1 rfl rfl rfl, hop.2⟩
            | drainLoop h' td => simp only [hp'] at hop ⊢; exact owns_lists hop rfl rfl rfl
            | _ => trivial } }

private theorem inv_takeSegmentFromPool {cfg : Config} {s : State} (I : Inv cfg s)
    {t h seg} (hown : s.owns t h) (hpool : seg ∈ s.segmentPool) :
    Inv cfg (stTakeSegmentFromPool t h seg s) := by
  have ⟨_, halloc, htid⟩ := hown
  have ⟨hmapped, hnone⟩ := (I.seg.mem_pool_iff seg).mp hpool
  have hreg : (s.segs seg).registered = true := by rw [I.seg.registered_iff_mapped seg, hmapped]
  have hnot_hsegs : seg ∉ (s.heaps h).segments := fun hm => by
    have := (I.seg.mem_heap_segs_iff h seg).mp hm; rw [hnone] at this; cases this
  have hall_unass : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false :=
    (I.seg.unowned_empty seg hnone).2
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stTakeSegmentFromPool, upd_same, halloc] at hua'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup.erase seg
          mem_pool_iff := fun seg' => by
            simp only [stTakeSegmentFromPool]; rw [I.seg.pool_nodup.mem_erase_iff]
            by_cases hss : seg' = seg
            · rw [hss]; simp [upd_same]
            · simp only [ne_eq, hss, not_false_eq_true, true_and, upd_other _ _ _ _ hss]; exact I.seg.mem_pool_iff seg'
          unmapped_zero := fun seg' hum => by
            by_cases hss : seg' = seg
            · rw [hss] at hum; simp [stTakeSegmentFromPool, upd_same, hmapped] at hum
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss] at hum ⊢; exact I.seg.unmapped_zero seg' hum
          unowned_empty := fun seg' hnone' => by
            by_cases hss : seg' = seg
            · rw [hss] at hnone'; simp [stTakeSegmentFromPool, upd_same] at hnone'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss] at hnone' ⊢; exact I.seg.unowned_empty seg' hnone'
          owned_props := fun seg' h' hsh => by
            by_cases hss : seg' = seg
            · rw [hss] at hsh ⊢; simp only [stTakeSegmentFromPool, upd_same, Option.some.injEq] at hsh
              subst hsh; simp [stTakeSegmentFromPool, upd_same, hmapped, hreg, halloc, htid]
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss] at hsh ⊢
              have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg' h' hsh
              by_cases hhh : h' = h
              · rw [hhh] at h3 h4 ⊢; simp only [upd_same]; exact ⟨h1, h2, h3, h4⟩
              · simp only [upd_other _ _ _ _ hhh]; exact ⟨h1, h2, h3, h4⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]
              exact List.nodup_cons.mpr ⟨hnot_hsegs, I.seg.heap_segs_nodup h⟩
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same, List.mem_cons]
              by_cases hss : seg' = seg
              · rw [hss]; simp [upd_same]
              · simp only [hss, false_or, upd_other _ _ _ _ hss]; exact I.seg.mem_heap_segs_iff h seg'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]
              by_cases hss : seg' = seg
              · rw [hss]; simp [upd_same, Ne.symm hhh]
                intro hm; have := (I.seg.mem_heap_segs_iff h' seg).mp hm; rw [hnone] at this; cases this
              · simp only [upd_other _ _ _ _ hss]; exact I.seg.mem_heap_segs_iff h' seg'
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stTakeSegmentFromPool, upd_same]; exact I.seg.mem_registry_iff seg
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss]; exact I.seg.mem_registry_iff seg'
          registered_iff_mapped := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stTakeSegmentFromPool, upd_same, hmapped, hreg]
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss]; exact I.seg.registered_iff_mapped seg' }
      page := pageBlockInv_copy I.page rfl
      pcas := preCasInv_copy I.pcas rfl rfl
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]; exact I.claim.remote_nodup h
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            have hm' : q ∈ (s.heaps h').remotePages := by
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simpa [stTakeSegmentFromPool, upd_same] using hm
              · simpa [stTakeSegmentFromPool, upd_other _ _ _ _ hhh] using hm
            have ⟨ha, hsh, hc⟩ := I.claim.mem_remote_props h' q hm'
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at ha; cases ha
            simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact ⟨ha, hsh, hc⟩
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at ha; cases ha
            refine ⟨ha, by simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact hsh, hc, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stTakeSegmentFromPool, upd_same]; exact hnr
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨hc, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]; exact h1 h
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact h1 h'
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stTakeSegmentFromPool, upd_same]; exact hm
              · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at h4; cases h4
            simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact ⟨h1, h2, h3, h4⟩
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
            simp only [stTakeSegmentFromPool]
            cases hp' : s.pc t' with
            | unfullWait h' q =>
              simp only [hp'] at hop ⊢
              have hne : cfg.segOf q ≠ seg := fun heq => by rw [hall_unass q heq] at hop; cases hop.2.2.1
              simp only [upd_other _ _ _ _ hne]; exact ⟨owns_lists hop.1 rfl rfl rfl, hop.2⟩
            | drainLoop h' td => simp only [hp'] at hop ⊢; exact owns_lists hop rfl rfl rfl
            | _ => trivial } }

private theorem inv_poolEmptySegment {cfg : Config} {s : State} (I : Inv cfg s)
    {h seg} (hseg : (s.segs seg).heap = some h)
    (hempty : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false) :
    Inv cfg (stPoolEmptySegment h seg s) := by
  have ⟨hmapped, hreg, halloc, _⟩ := I.seg.owned_props seg h hseg
  have hnot_pool : seg ∉ s.segmentPool := fun hm => by
    have := ((I.seg.mem_pool_iff seg).mp hm).2; rw [hseg] at this; cases this
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stPoolEmptySegment, upd_same, halloc] at hua'
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := List.nodup_cons.mpr ⟨hnot_pool, I.seg.pool_nodup⟩
          mem_pool_iff := fun seg' => by
            simp only [stPoolEmptySegment, List.mem_cons]
            by_cases hss : seg' = seg
            · rw [hss]; simp [upd_same, hmapped]
            · simp only [hss, false_or, upd_other _ _ _ _ hss]; exact I.seg.mem_pool_iff seg'
          unmapped_zero := fun seg' hum => by
            by_cases hss : seg' = seg
            · rw [hss] at hum; simp [stPoolEmptySegment, upd_same, hmapped] at hum
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss] at hum ⊢; exact I.seg.unmapped_zero seg' hum
          unowned_empty := fun seg' hnone' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stPoolEmptySegment, upd_same]; exact hempty
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss] at hnone' ⊢; exact I.seg.unowned_empty seg' hnone'
          owned_props := fun seg' h' hsh => by
            by_cases hss : seg' = seg
            · rw [hss] at hsh; simp [stPoolEmptySegment, upd_same] at hsh
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss] at hsh ⊢
              have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg' h' hsh
              by_cases hhh : h' = h
              · rw [hhh] at h3 h4 ⊢; simp only [upd_same]; exact ⟨h1, h2, h3, h4⟩
              · simp only [upd_other _ _ _ _ hhh]; exact ⟨h1, h2, h3, h4⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact (I.seg.heap_segs_nodup h).erase seg
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; rw [(I.seg.heap_segs_nodup h).mem_erase_iff]
              by_cases hss : seg' = seg
              · rw [hss]; simp [upd_same]
              · simp only [ne_eq, hss, not_false_eq_true, true_and, upd_other _ _ _ _ hss]; exact I.seg.mem_heap_segs_iff h seg'
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]
              by_cases hss : seg' = seg
              · rw [hss]; simp only [upd_same, reduceCtorEq, iff_false]
                intro hm; have := (I.seg.mem_heap_segs_iff h' seg).mp hm
                rw [hseg] at this; cases this; exact hhh rfl
              · simp only [upd_other _ _ _ _ hss]; exact I.seg.mem_heap_segs_iff h' seg'
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stPoolEmptySegment, upd_same]; exact I.seg.mem_registry_iff seg
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss]; exact I.seg.mem_registry_iff seg'
          registered_iff_mapped := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stPoolEmptySegment, upd_same, hmapped, hreg]
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss]; exact I.seg.registered_iff_mapped seg' }
      page := pageBlockInv_copy I.page rfl
      pcas := preCasInv_copy I.pcas rfl rfl
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact I.claim.remote_nodup h
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            have hm' : q ∈ (s.heaps h').remotePages := by
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simpa [stPoolEmptySegment, upd_same] using hm
              · simpa [stPoolEmptySegment, upd_other _ _ _ _ hhh] using hm
            have ⟨ha, hsh, hc⟩ := I.claim.mem_remote_props h' q hm'
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hempty q heq] at ha; cases ha
            simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact ⟨ha, hsh, hc⟩
          drainLoop_props := fun t' h' td hp' => by
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have ⟨ha, hsh, hc, hnr⟩ := hall q hq
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hempty q heq] at ha; cases ha
            refine ⟨ha, by simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact hsh, hc, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stPoolEmptySegment, upd_same]; exact hnr
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            refine ⟨hc, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact h1 h
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact h1 h'
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stPoolEmptySegment, upd_same]; exact hm
              · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
            have hne : cfg.segOf q ≠ seg := fun heq => by rw [hempty q heq] at h4; cases h4
            simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact ⟨h1, h2, h3, h4⟩
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
            simp only [stPoolEmptySegment]
            cases hp' : s.pc t' with
            | unfullWait h' q =>
              simp only [hp'] at hop ⊢
              have hne : cfg.segOf q ≠ seg := fun heq => by rw [hempty q heq] at hop; cases hop.2.2.1
              simp only [upd_other _ _ _ _ hne]; exact ⟨owns_lists hop.1 rfl rfl rfl, hop.2⟩
            | drainLoop h' td => simp only [hp'] at hop ⊢; exact owns_lists hop rfl rfl rfl
            | _ => trivial } }

private theorem inv_purgePage {cfg : Config} {s : State} (I : Inv cfg s)
    {p} (hunassigned : (s.pages p).assigned = false) :
    Inv cfg (stPurgePage p s) :=
  inv_of_purge_unassigned I rfl rfl rfl rfl rfl rfl (fun q => by
    by_cases hqp : q = p
    · rw [hqp]; right; exact ⟨hunassigned, by simp [stPurgePage, upd_same]⟩
    · left; simp [stPurgePage, upd_other _ _ _ _ hqp])

private theorem inv_purgePooledSegment {cfg : Config} {s : State} (I : Inv cfg s)
    {seg} (hpool : seg ∈ s.segmentPool) :
    Inv cfg (stPurgePooledSegment cfg seg s) := by
  have ⟨_, hnone⟩ := (I.seg.mem_pool_iff seg).mp hpool
  exact inv_of_purge_unassigned I rfl rfl rfl rfl rfl rfl (fun q => by
    by_cases hqs : cfg.segOf q = seg
    · right; exact ⟨(I.seg.unowned_empty seg hnone).2 q hqs, by simp [stPurgePooledSegment, hqs]⟩
    · left; simp [stPurgePooledSegment, hqs])

/-! ### Preservation Lemmas: Group 2 (All 8 Idle-Owner Single-Page Ops via `inv_of_idle_owner_page_update`) -/

private theorem inv_allocPage {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p bin} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hunassigned : (s.pages p).assigned = false) :
    Inv cfg (stAllocPage cfg p bin s) := by
  have hu := I.page.unassigned_zero p hunassigned
  exact inv_of_idle_owner_page_update I hidle hown hseg rfl
    (by simp [hu.2.2.2.2.2.2.2.2.1]) (by simp [hu.2.2.2.2.2.2.1])
    ⟨rfl, rfl, Nat.zero_le _, rfl, rfl, List.nodup_nil,
      fun b => by simp [PageState.carved], rfl, rfl⟩

private theorem inv_extendFree {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p k} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hfree : (s.pages p).free = []) (hkle : (s.pages p).bump + k ≤ (s.pages p).cap) :
    Inv cfg (stExtendFree p k s) := by
  have hp := I.page.assigned_props p hass
  have hnd_old : ((s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).threadFree).Nodup := by
    have := hp.2.2.2.2.2.1; simp [PageState.carved, hfree] at this ⊢; exact this
  have hmem_old : ∀ b, b ∈ ((s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).threadFree) ↔
      b < (s.pages p).bump := fun b => by
    have := hp.2.2.2.2.2.2.1 b; simp [PageState.carved, hfree] at this ⊢; exact this
  have hperm_new : ({ (s.pages p) with free := List.range' (s.pages p).bump k, restPurged := false, bump := (s.pages p).bump + k } : PageState).carved.Perm
      (((s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).threadFree) ++ List.range' (s.pages p).bump k) := by
    simp only [PageState.carved, List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  refine inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl ?_
  refine ⟨hp.1, hp.2.1, hkle, hp.2.2.2.1, hp.2.2.2.2.1, ?_, ?_, hp.2.2.2.2.2.2.2.1, ?_⟩
  · rw [hperm_new.nodup_iff, List.nodup_append]
    refine ⟨hnd_old, List.nodup_range' 1 (by simp), fun a ha b hb => ?_⟩
    have ha' : a < (s.pages p).bump := (hmem_old a).mp ha
    have hb' : (s.pages p).bump ≤ b ∧ b < (s.pages p).bump + k := mem_range'_one.mp hb
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ha' hb'.1)
  · intro b
    change b ∈ ({ (s.pages p) with free := List.range' (s.pages p).bump k, restPurged := false, bump := (s.pages p).bump + k } : PageState).carved ↔ b < (s.pages p).bump + k
    rw [hperm_new.mem_iff, List.mem_append, hmem_old, mem_range'_one]
    constructor
    · rintro (h1 | ⟨_, h2⟩)
      · exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      · exact h2
    · intro hlt
      cases Nat.lt_or_ge b (s.pages p).bump with
      | inl h1 => exact Or.inl h1
      | inr h1 => exact Or.inr ⟨h1, hlt⟩
  · change (s.pages p).used + (List.range' (s.pages p).bump k).length = (s.pages p).bump + k
    rw [List.length_range']; have := hp.2.2.2.2.2.2.2.2; rw [hfree, List.length_nil] at this; omega

private theorem inv_allocFast {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p b bs} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hfree : (s.pages p).free = b :: bs) :
    Inv cfg (stAllocFast p b bs s) := by
  have hp := I.page.assigned_props p hass
  have hperm : ({ (s.pages p) with free := bs, used := (s.pages p).used + 1, live := b :: (s.pages p).live } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved, hfree]; exact perm_move_head_to_first
  refine inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl ?_
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, ?_⟩
  · change (s.pages p).used + 1 = (b :: (s.pages p).live).length + (s.pages p).preCas.length + (s.pages p).threadFree.length
    simp only [List.length_cons]; omega
  · change (s.pages p).used + 1 + bs.length = (s.pages p).bump
    have := hp.2.2.2.2.2.2.2.2; rw [hfree, List.length_cons] at this; omega

private theorem inv_takeRemote {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hfree : (s.pages p).free = []) :
    Inv cfg (stTakeRemote p s) := by
  have hp := I.page.assigned_props p hass
  have hperm : (doTakeRemote (s.pages p)).carved.Perm (s.pages p).carved := by
    simp only [doTakeRemote, PageState.carved, hfree]; exact perm_take_remote
  refine inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl ?_
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, ?_⟩
  · change (s.pages p).used - (s.pages p).threadFree.length = (s.pages p).live.length + (s.pages p).preCas.length + 0
    have := hp.2.2.2.2.2.2.2.1; omega
  · change (s.pages p).used - (s.pages p).threadFree.length + (s.pages p).threadFree.length = (s.pages p).bump
    have hu := hp.2.2.2.2.2.2.2.1
    have hb := hp.2.2.2.2.2.2.2.2; rw [hfree, List.length_nil] at hb; omega

theorem upToLast_le (inUse : List BlockIdx) (n : Nat) : upToLast inUse n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => unfold upToLast; split <;> omega

/-- All blocks in use are among these. -/
theorem lt_upToLast {inUse : List BlockIdx} {b n : Nat} (hb : b ∈ inUse) (hn : b < n) : b < upToLast inUse n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold upToLast
    split
    · omega
    · rename_i hnot
      have : b ≠ n := fun h => hnot (h ▸ hb)
      exact ih (by omega)

/-- And there is no free rest behind: the last of them is in use. -/
theorem upToLast_last {inUse : List BlockIdx} {n : Nat} (h : 0 < upToLast inUse n) : upToLast inUse n - 1 ∈ inUse := by
  induction n with
  | zero => simp [upToLast] at h
  | succ n ih =>
    unfold upToLast at h ⊢
    split
    · rename_i hin; simpa using hin
    · rename_i hnot; simp only [hnot, ↓reduceIte] at h; exact ih h

private theorem inv_settle {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p n} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hn : n = upToLast (s.pages p).inUse (s.pages p).bump ∨ n = (s.pages p).bump) :
    Inv cfg (stSettle p n s) := by
  obtain ⟨hpur, hcap, hle, hq, hf, hnd, hcov, hused, hbump⟩ := I.page.assigned_props p hass
  have hnle : n ≤ (s.pages p).bump := by
    rcases hn with h | h
    · exact h ▸ upToLast_le _ _
    · exact h ▸ Nat.le_refl _
  have hnd0 := hnd
  simp only [PageState.carved, List.append_assoc] at hnd0
  rw [← List.append_assoc] at hnd0
  have hndU : (s.pages p).inUse.Nodup := (List.nodup_append.mp hnd0).1
  have hin : ∀ b ∈ (s.pages p).inUse, b < n := fun b hb => by
    have hb' : b < (s.pages p).bump := (hcov b).mp (by
      rw [PageState.carved]; exact List.mem_append_left _ (List.mem_append_left _ hb))
    rcases hn with h | h
    · exact h ▸ lt_upToLast hb hb'
    · exact h ▸ hb'
  have hlen : (s.pages p).inUse.length = (s.pages p).live.length + (s.pages p).preCas.length := by
    simp [PageState.inUse]
  have hcarved : (doSettle n (s.pages p)).carved =
      (s.pages p).inUse ++ (List.range n).filter (fun b => b ∉ (s.pages p).inUse) := by
    simp only [doSettle, PageState.carved, PageState.inUse, List.append_nil]
  have hmem : ∀ b, b ∈ (doSettle n (s.pages p)).carved ↔ b < n := by
    intro b
    rw [hcarved, List.mem_append, List.mem_filter, List.mem_range]
    by_cases hb : b ∈ (s.pages p).inUse
    · simp [hb, hin b hb]
    · simp [hb]
  have hnd' : (doSettle n (s.pages p)).carved.Nodup := by
    rw [hcarved, List.nodup_append]
    refine ⟨hndU, List.Nodup.sublist List.filter_sublist List.nodup_range, fun a ha b hb hab => ?_⟩
    rw [List.mem_filter] at hb
    exact absurd (hab ▸ ha) (by simpa using hb.2)
  have hcount : (doSettle n (s.pages p)).carved.length = n := by
    rw [((List.perm_ext_iff_of_nodup hnd' List.nodup_range).mpr fun b => by rw [hmem, List.mem_range]).length_eq, List.length_range]
  rw [hcarved, List.length_append] at hcount
  refine inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl
    ⟨hpur, hcap, Nat.le_trans hnle hle, hq, hf, hnd', hmem, ?_, ?_⟩
  · simp only [doSettle, List.length_nil]; omega
  · simp only [doSettle]; omega

private theorem inv_markFullWin {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true) :
    Inv cfg (stMarkFullWin p s) := by
  have hp := I.page.assigned_props p hass
  exact inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, rfl, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

private theorem inv_freeLocalNotFull {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p b} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hlive : b ∈ (s.pages p).live) :
    Inv cfg (stFreeLocalNotFull p b s) := by
  have hp := I.page.assigned_props p hass
  have hperm : ({ (s.pages p) with free := b :: (s.pages p).free, used := (s.pages p).used - 1, live := (s.pages p).live.erase b } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved]; exact perm_move_first_to_third hlive
  have helen : ((s.pages p).live.erase b).length = (s.pages p).live.length - 1 := List.length_erase_of_mem hlive
  have hlpos : 0 < (s.pages p).live.length := List.length_pos_of_mem hlive
  refine inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl ?_
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, ?_⟩
  · change (s.pages p).used - 1 = ((s.pages p).live.erase b).length + (s.pages p).preCas.length + (s.pages p).threadFree.length
    omega
  · change (s.pages p).used - 1 + (b :: (s.pages p).free).length = (s.pages p).bump
    simp only [List.length_cons]; omega

private theorem inv_sweepUnfullWin {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hnclaim : (s.pages p).tfClaimed = false) :
    Inv cfg (stSweepUnfullWin p s) := by
  have hp := I.page.assigned_props p hass
  exact inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, by simp [hnclaim],
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

private theorem inv_sweepUnfullClaimed {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hfull : (s.pages p).inFull = true) (hclaim : (s.pages p).tfClaimed = true) :
    Inv cfg (stSweepUnfullClaimed p s) := by
  have hp := I.page.assigned_props p hass
  exact inv_of_idle_owner_page_update I hidle hown hseg hass rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by simp [hfull, hclaim],
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

/-! ### Preservation Lemmas: Group 3 (`free_local_slow` `unfullWait` & `reclaimPage`) -/

private theorem inv_freeLocalFullStart {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p b} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hfull : (s.pages p).inFull = true) (hlive : b ∈ (s.pages p).live) :
    Inv cfg (stFreeLocalFullStart t h p b s) := by
  have hp := I.page.assigned_props p hass
  have hperm : ({ (s.pages p) with free := b :: (s.pages p).free, used := (s.pages p).used - 1, live := (s.pages p).live.erase b } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved]; exact perm_move_first_to_third hlive
  have helen : ((s.pages p).live.erase b).length = (s.pages p).live.length - 1 := List.length_erase_of_mem hlive
  have hlpos : 0 < (s.pages p).live.length := List.length_pos_of_mem hlive
  have hno_unfull : ∀ t' h', s.pc t' ≠ .unfullWait h' p := by
    intro t' h' hp'
    have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
    have heq : h' = h := by rw [hseg] at hop; cases hop.2.1; rfl
    subst heq
    exact heap_owner_not_idle_contra hown hidle hop.1 (by rw [hp']; intro x; cases x)
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stFreeLocalFullStart] at hnone; rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stFreeLocalFullStart, upd_same, hass] at hna
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFreeLocalFullStart, upd_same]
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, ?_⟩
              · change (s.pages p).used - 1 = ((s.pages p).live.erase b).length + (s.pages p).preCas.length + (s.pages p).threadFree.length
                omega
              · change (s.pages p).used - 1 + (b :: (s.pages p).free).length = (s.pages p).bump
                simp only [List.length_cons]; omega
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFreeLocalFullStart, upd_same]; exact I.pcas.preCas_nodup p
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            have hq_pc : ((stFreeLocalFullStart t h p b s).pages q).preCas = (s.pages q).preCas := by
              by_cases hqp : q = p
              · rw [hqp]; simp [stFreeLocalFullStart, upd_same]
              · simp [stFreeLocalFullStart, upd_other _ _ _ _ hqp]
            rw [hq_pc]
            by_cases htt : t' = t
            · rw [htt]; simp only [stFreeLocalFullStart, upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b'; simp only [hidle, pcPreCas] at this; exact this
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b' }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [stFreeLocalFullStart, upd_same]; exact I.claim.mem_remote_props h' p hm
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp]; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFreeLocalFullStart, upd_same] at hp'
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [stFreeLocalFullStart, upd_same]; exact hall p hq
              · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp]; exact hall q hq
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFreeLocalFullStart, upd_same, pcHoldsClaim] at htok
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt] at htok
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hc ⊢; simp only [stFreeLocalFullStart, upd_same]; exact hc
                · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp]; exact hc
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFreeLocalFullStart, upd_same, pcDrainTodo]
                · simp only [stFreeLocalFullStart, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFreeLocalFullStart, upd_same, pcHoldsClaim] at ht''
                · simp only [stFreeLocalFullStart, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            have hc' : (s.pages q).tfClaimed = true := by
              by_cases hqp : q = p
              · rw [hqp] at hc ⊢; simpa [stFreeLocalFullStart, upd_same] using hc
              · simpa [stFreeLocalFullStart, upd_other _ _ _ _ hqp] using hc
            rcases I.claim.claimed_source q hc' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsClaim] at htok
              · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFreeLocalFullStart, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFreeLocalFullStart, upd_same] at hp'
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stFreeLocalFullStart, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stFreeLocalFullStart, upd_same]; exact h4
              · simp only [stFreeLocalFullStart, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFreeLocalFullStart, upd_same] at hp'
            · simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stFreeLocalFullStart, upd_same, hseg, hass, hfull]; exact hown
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stFreeLocalFullStart, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop ⊢
                have hne : q ≠ p := fun heq => hno_unfull t' h' (heq ▸ hp')
                simp only [upd_other _ _ _ _ hne]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

/-- Shared helper for `unfullClearWin` and `unfullAlreadyClaimed` (both transition
    `.unfullWait h p` → `.idle`, preserving `assigned`, `tfClaimed`, `preCas`, `carved`). -/
private theorem inv_unfull_step {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} {pg' : PageState}
    (hpc : s.pc t = .unfullWait h p)
    (hass' : pg'.assigned = true) (hclaim_eq : pg'.tfClaimed = (s.pages p).tfClaimed)
    (hpc_eq : pg'.preCas = (s.pages p).preCas)
    (hpg'_ok : pg'.purged = false ∧ pg'.cap = cfg.binCap p pg'.bin ∧ pg'.bump ≤ pg'.cap ∧
      pg'.inBinQueue = !pg'.inFull ∧ pg'.inFull = (pg'.tfFull || pg'.tfClaimed) ∧
      pg'.carved.Nodup ∧ (∀ b, b ∈ pg'.carved ↔ b < pg'.bump) ∧
      pg'.used = pg'.live.length + pg'.preCas.length + pg'.threadFree.length ∧
      pg'.used + pg'.free.length = pg'.bump) :
    Inv cfg { s with pages := upd s.pages p pg', pc := upd s.pc t .idle } := by
  have hop := I.pc.owner_pc t; unfold pcOwnerProp at hop; rw [hpc] at hop
  obtain ⟨hown, hseg, _, _⟩ := hop
  have ⟨ht, _, _⟩ := hown
  have hno_other_unfull : ∀ t' h', t' ≠ t → s.pc t' ≠ .unfullWait h' p := by
    intro t' h' hne hp'
    have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop'
    have heq : h' = h := by rw [hseg] at hop'; cases hop'.2.1; rfl
    subst heq; exact hne (owner_unique hop'.1 hown)
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [upd_same, hass'] at hna
            · simp only [upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact hpg'_ok
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hpc_eq]; exact I.pcas.preCas_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            have hq_pc : (upd s.pages p pg' q).preCas = (s.pages q).preCas := by
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, hpc_eq]
              · simp [upd_other _ _ _ _ hqp]
            rw [hq_pc]
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at this; exact this
            · simp only [upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            have ⟨ha, hsh, hc⟩ := I.claim.mem_remote_props h' q hm
            by_cases hqp : q = p
            · rw [hqp] at hc ⊢; simp only [upd_same, hass', hclaim_eq]; exact ⟨trivial, hqp ▸ hsh, hc⟩
            · simp only [upd_other _ _ _ _ hqp]; exact ⟨ha, hsh, hc⟩
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have ⟨ha, hsh, hc, hnr⟩ := hall q hq
              by_cases hqp : q = p
              · rw [hqp] at hc ⊢; simp only [upd_same, hass', hclaim_eq]; exact ⟨trivial, hqp ▸ hsh, hc, hqp ▸ hnr⟩
              · simp only [upd_other _ _ _ _ hqp]; exact ⟨ha, hsh, hc, hnr⟩
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [upd_same, pcHoldsClaim] at htok
            · simp only [upd_other _ _ _ _ htt] at htok
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hc ⊢; simp only [upd_same, hclaim_eq]; exact hc
                · simp only [upd_other _ _ _ _ hqp]; exact hc
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [upd_same, pcDrainTodo]
                · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [upd_same, pcHoldsClaim] at ht''
                · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            have hc' : (s.pages q).tfClaimed = true := by
              by_cases hqp : q = p
              · rw [hqp] at hc ⊢; simp only [upd_same, hclaim_eq] at hc; exact hc
              · simp only [upd_other _ _ _ _ hqp] at hc; exact hc
            rcases I.claim.claimed_source q hc' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsClaim] at htok
              · simp only [upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, hass']
              · simp only [upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [upd_same]
            · have hop' := I.pc.owner_pc t'; unfold pcOwnerProp at hop' ⊢
              simp only [upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop' ⊢
                have hne : q ≠ p := fun heq => hno_other_unfull t' h' htt (heq ▸ hp')
                simp only [upd_other _ _ _ _ hne]; exact hop'
              | drainLoop h' td => simp only [hp'] at hop' ⊢; exact hop'
              | _ => trivial } }

private theorem inv_unfullClearWin {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hpc : s.pc t = .unfullWait h p) (hnclaim : (s.pages p).tfClaimed = false) :
    Inv cfg (stUnfullClearWin t p s) := by
  have hop := I.pc.owner_pc t; unfold pcOwnerProp at hop; rw [hpc] at hop
  have hp := I.page.assigned_props p hop.2.2.1
  exact inv_unfull_step I hpc hop.2.2.1 rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, by simp [hnclaim],
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

private theorem inv_unfullAlreadyClaimed {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hpc : s.pc t = .unfullWait h p) (hclaim : (s.pages p).tfClaimed = true) :
    Inv cfg (stUnfullAlreadyClaimed t p s) := by
  have hop := I.pc.owner_pc t; unfold pcOwnerProp at hop; rw [hpc] at hop
  have hp := I.page.assigned_props p hop.2.2.1
  exact inv_unfull_step I hpc hop.2.2.1 rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by simp [hop.2.2.2, hclaim],
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

/-- **Crown-jewel reclamation lemma of `75cce172b`:**
    When `used = threadFree.length` AND `tfClaimed = false`, `doFreePage` drops the remote list
    unwalked and zeroes `thread_free` safely because `no_fr_when_quiescent` guarantees ZERO active
    remote freers, ZERO remote-stack entries, and ZERO drain entries for `p`! -/
private theorem inv_reclaimPage_fixed {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.owns t h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hempty : (s.pages p).used = (s.pages p).threadFree.length)
    (hnclaim : (s.pages p).tfClaimed = false) :
    Inv cfg (stReclaimPage p s) := by
  have ⟨hno_fr, hno_rem, hno_drain⟩ := no_fr_when_quiescent I hass hempty hnclaim
  have ⟨_, _, hno_tok⟩ := no_claim_when_false I hnclaim
  have hno_unfull : ∀ t' h', s.pc t' ≠ .unfullWait h' p := by
    intro t' h' hp'
    have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
    have heq : h' = h := by rw [hseg] at hop; cases hop.2.1; rfl
    subst heq; exact heap_owner_not_idle_contra hown hidle hop.1 (by rw [hp']; intro x; cases x)
  have hno_preCas : ∀ t' b, ¬pcPreCas (s.pc t') p b := fun t' b hpc => by
    apply hno_fr t'
    cases hpct : s.pc t' <;> simp [pcPreCas, pcInFreeRemote, hpct] at hpc ⊢
    exact hpc.1
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · rw [hqp]; simp [stReclaimPage, upd_same, doFreePage]
              · simp only [stReclaimPage, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp]; simp [stReclaimPage, upd_same, doFreePage]
            · simp only [stReclaimPage, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp] at ha; simp [stReclaimPage, upd_same, doFreePage] at ha
            · simp only [stReclaimPage, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp [stReclaimPage, upd_same, doFreePage]
            · simp only [stReclaimPage, upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            by_cases hqp : q = p
            · rw [hqp]; simp [stReclaimPage, upd_same, doFreePage, hno_preCas t' b]
            · simp only [stReclaimPage, upd_other _ _ _ _ hqp]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            have hne : q ≠ p := fun heq => hno_rem h' (heq ▸ hm)
            simp only [stReclaimPage, upd_other _ _ _ _ hne]; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            simp only [stReclaimPage] at hp'
            have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
            refine ⟨hnd, fun q hq => ?_⟩
            have hne : q ≠ p := fun heq => hno_drain t' h' (by simp [pcDrainTodo, hp', heq ▸ hq])
            simp only [stReclaimPage, upd_other _ _ _ _ hne]; exact hall q hq
          claim_excl := fun t' q htok => by
            have hne : q ≠ p := fun heq => hno_tok t' (heq ▸ htok)
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
            exact ⟨by simp only [stReclaimPage, upd_other _ _ _ _ hne]; exact hc, h1, h2, h3⟩
          claimed_source := fun q hc => by
            by_cases hqp : q = p
            · rw [hqp] at hc; simp [stReclaimPage, upd_same, doFreePage] at hc
            · simp only [stReclaimPage, upd_other _ _ _ _ hqp] at hc; exact I.claim.claimed_source q hc }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q oh hfr => by
            simp only [stReclaimPage] at hfr
            have hne : q ≠ p := fun heq => by
              apply hno_fr t'; subst heq
              cases hpct : s.pc t' <;> simp [pcFreeRemoteOrigHeap, pcInFreeRemote, hpct] at hfr ⊢ <;> exact hfr.1
            simp only [stReclaimPage, upd_other _ _ _ _ hne]; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
            simp only [stReclaimPage]
            cases hp' : s.pc t' with
            | unfullWait h' q =>
              simp only [hp'] at hop ⊢
              have hne : q ≠ p := fun heq => hno_unfull t' h' (heq ▸ hp')
              simp only [upd_other _ _ _ _ hne]; exact hop
            | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
            | _ => trivial } }

/-! ### Preservation Lemmas: Group 4 (`drain_remote_pages`: `drainStart`, `drainStep`, `drainDone`) -/

private theorem inv_drainStart {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.owns t h) :
    Inv cfg (stDrainStart t h s) := by
  have ⟨_, halloc, _⟩ := hown
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stDrainStart, upd_same, halloc] at hua'
            · simp only [stDrainStart, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stDrainStart, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero, unowned_empty := I.seg.unowned_empty
          owned_props := fun seg h' hsh => by
            have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg h' hsh
            by_cases hhh : h' = h
            · rw [hhh] at h3 h4 ⊢; simp only [stDrainStart, upd_same]; exact ⟨h1, h2, h3, h4⟩
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact ⟨h1, h2, h3, h4⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stDrainStart, upd_same]; exact I.seg.heap_segs_nodup h
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stDrainStart, upd_same]; exact I.seg.mem_heap_segs_iff h seg
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup, mem_registry_iff := I.seg.mem_registry_iff
          registered_iff_mapped := I.seg.registered_iff_mapped }
      page := pageBlockInv_copy I.page rfl
      pcas :=
        { preCas_nodup := I.pcas.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stDrainStart, upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b; simp only [hidle, pcPreCas] at this; exact this
            · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stDrainStart, upd_same]
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            by_cases hhh : h' = h
            · rw [hhh] at hm; simp [stDrainStart, upd_same] at hm
            · simp only [stDrainStart, upd_other _ _ _ _ hhh] at hm; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [stDrainStart, upd_same, PC.drainLoop.injEq] at hp'
              obtain ⟨rfl, rfl⟩ := hp'
              refine ⟨I.claim.remote_nodup h, fun q hq => ?_⟩
              have ⟨ha, hsh, hc⟩ := I.claim.mem_remote_props h q hq
              exact ⟨ha, hsh, hc, by simp [stDrainStart, upd_same]⟩
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have ⟨ha, hsh, hc, hnr⟩ := hall q hq
              refine ⟨ha, hsh, hc, ?_⟩
              by_cases hhh : h' = h
              · rw [hhh]; simp [stDrainStart, upd_same]
              · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stDrainStart, upd_same, pcHoldsClaim] at htok
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at htok
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨hc, fun h' => ?_, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hhh : h' = h
                · rw [hhh]; simp [stDrainStart, upd_same]
                · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact h1 h'
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp only [stDrainStart, upd_same, pcDrainTodo]
                  split
                  · exact h1 h
                  · simp
                · simp only [stDrainStart, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stDrainStart, upd_same, pcHoldsClaim] at ht''
                · simp only [stDrainStart, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · by_cases hhh : h' = h
              · rw [hhh] at hm; right; left; exact ⟨t, h, by simp [stDrainStart, upd_same, pcDrainTodo, hm]⟩
              · left; exact ⟨h', by simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact hm⟩
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsClaim] at htok
              · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stDrainStart, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainStart, upd_same] at hp'
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stDrainStart, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainStart, upd_same] at hp'
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp only [stDrainStart, upd_same]; exact owns_lists hown rfl rfl rfl
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stDrainStart, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q => simp only [hp'] at hop ⊢; exact ⟨owns_lists hop.1 rfl rfl rfl, hop.2⟩
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact owns_lists hop rfl rfl rfl
              | _ => trivial } }

private theorem inv_drainStep {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p rest} (hpc : s.pc t = .drainLoop h (p :: rest)) :
    Inv cfg (stDrainStep t h p rest s) := by
  have hown : s.owns t h := by
    have hop := I.pc.owner_pc t; unfold pcOwnerProp at hop; rw [hpc] at hop; exact hop
  have ⟨ht, _, _⟩ := hown
  have ⟨hnd_pr, hall⟩ := I.claim.drainLoop_props t h (p :: rest) hpc
  have ⟨hp_nrest, hnd_rest⟩ := List.nodup_cons.mp hnd_pr
  have ⟨hp_ass, hp_seg, _, hp_nrem⟩ := hall p (List.mem_cons_self ..)
  have hp := I.page.assigned_props p hp_ass
  have hp_not_any_rem : ∀ h', p ∉ (s.heaps h').remotePages := fun h' hm => by
    have ⟨_, hsh', _⟩ := I.claim.mem_remote_props h' p hm
    rw [hp_seg] at hsh'; cases hsh'; exact hp_nrem hm
  have hp_not_tok : ∀ t', ¬pcHoldsClaim (s.pc t') p := fun t' htok =>
    (I.claim.claim_excl t' p htok).2.2.1 t h (by simp [pcDrainTodo, hpc])
  have hp_not_other_drain : ∀ t' h', t' ≠ t → p ∉ pcDrainTodo (s.pc t') h' := by
    intro t' h' hne hm
    cases hp' : s.pc t' with
    | drainLoop h1 td =>
      simp only [pcDrainTodo, hp'] at hm
      by_cases heq : h1 = h'
      · subst heq; simp only [↓reduceIte] at hm
        have ⟨_, hsh1, _, _⟩ := (I.claim.drainLoop_props t' h1 td hp').2 p hm
        rw [hp_seg] at hsh1; cases hsh1
        have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop'
        exact hne (owner_unique hop' hown)
      · simp only [heq, ↓reduceIte] at hm; cases hm
    | _ => simp [pcDrainTodo, hp'] at hm
  have hno_other_unfull : ∀ t' h', t' ≠ t → s.pc t' ≠ .unfullWait h' p := by
    intro t' h' hne hp'
    have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop'
    have heq : h' = h := by rw [hp_seg] at hop'; cases hop'.2.1; rfl
    subst heq; exact hne (owner_unique hop'.1 hown)
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stDrainStep] at hnone; rw [hqp] at hq; rw [hq] at hp_seg; rw [hnone] at hp_seg; cases hp_seg
              · simp only [stDrainStep, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stDrainStep, upd_same, hp_ass] at hna
            · simp only [stDrainStep, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stDrainStep, upd_same]
              exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, rfl,
                hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
            · simp only [stDrainStep, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stDrainStep, upd_same]; exact I.pcas.preCas_nodup p
            · simp only [stDrainStep, upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            have hq_pc : ((stDrainStep t h p rest s).pages q).preCas = (s.pages q).preCas := by
              by_cases hqp : q = p
              · rw [hqp]; simp [stDrainStep, upd_same]
              · simp [stDrainStep, upd_other _ _ _ _ hqp]
            rw [hq_pc]
            by_cases htt : t' = t
            · rw [htt]; simp only [stDrainStep, upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at this; exact this
            · simp only [stDrainStep, upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            have hne : q ≠ p := fun heq => hp_not_any_rem h' (heq ▸ hm)
            simp only [stDrainStep, upd_other _ _ _ _ hne]; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [stDrainStep, upd_same, PC.drainLoop.injEq] at hp'
              obtain ⟨rfl, rfl⟩ := hp'
              refine ⟨hnd_rest, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => hp_nrest (heq ▸ hq)
              simp only [stDrainStep, upd_other _ _ _ _ hne]; exact hall q (List.mem_cons_of_mem _ hq)
            · simp only [stDrainStep, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall'⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => hp_not_other_drain t' h' htt (by simp [pcDrainTodo, hp', heq ▸ hq])
              simp only [stDrainStep, upd_other _ _ _ _ hne]; exact hall' q hq
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stDrainStep, upd_same, pcHoldsClaim] at htok
            · simp only [stDrainStep, upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => hp_not_tok t' (heq ▸ htok)
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨by simp only [stDrainStep, upd_other _ _ _ _ hne]; exact hc, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp only [stDrainStep, upd_same, pcDrainTodo]
                  split
                  · intro hm; exact h2 t h (by simp [pcDrainTodo, hpc, List.mem_cons_of_mem _ hm])
                  · simp
                · simp only [stDrainStep, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stDrainStep, upd_same, pcHoldsClaim] at ht''
                · simp only [stDrainStep, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            by_cases hqp : q = p
            · rw [hqp] at hc; simp [stDrainStep, upd_same] at hc
            · simp only [stDrainStep, upd_other _ _ _ _ hqp] at hc
              rcases I.claim.claimed_source q hc with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
              · exact Or.inl h1
              · right; left; refine ⟨t', h', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at hm ⊢; simp only [pcDrainTodo, hpc] at hm
                  by_cases heq : h = h'
                  · subst heq; simp only [↓reduceIte, List.mem_cons] at hm
                    rcases hm with rfl | hmr
                    · exact absurd rfl hqp
                    · simp [stDrainStep, upd_same, pcDrainTodo, hmr]
                  · simp only [heq, ↓reduceIte] at hm; cases hm
                · simp only [stDrainStep, upd_other _ _ _ _ htt]; exact hm
              · right; right; refine ⟨t', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at htok; simp [hpc, pcHoldsClaim] at htok
                · simp only [stDrainStep, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stDrainStep, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainStep, upd_same] at hp'
            · simp only [stDrainStep, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stDrainStep, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stDrainStep, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stDrainStep, upd_same]; exact h4
              · simp only [stDrainStep, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainStep, upd_same] at hp'
            · simp only [stDrainStep, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp only [stDrainStep, upd_same]; exact hown
            · have hop' := I.pc.owner_pc t'; unfold pcOwnerProp at hop' ⊢
              simp only [stDrainStep, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop' ⊢
                have hne : q ≠ p := fun heq => hno_other_unfull t' h' htt (heq ▸ hp')
                simp only [upd_other _ _ _ _ hne]; exact hop'
              | drainLoop h' td => simp only [hp'] at hop' ⊢; exact hop'
              | _ => trivial } }

private theorem inv_drainDone {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (hpc : s.pc t = .drainLoop h []) :
    Inv cfg (stDrainDone t s) := by
  have hown : s.owns t h := by
    have hop := I.pc.owner_pc t; unfold pcOwnerProp at hop; rw [hpc] at hop; exact hop
  have ⟨ht, _, _⟩ := hown
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      pcas :=
        { preCas_nodup := I.pcas.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stDrainDone, upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at this; exact this
            · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := I.claim.remote_nodup, mem_remote_props := I.claim.mem_remote_props
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainDone, upd_same] at hp'
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'; exact I.claim.drainLoop_props t' h' td hp'
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stDrainDone, upd_same, pcHoldsClaim] at htok
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at htok
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨hc, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stDrainDone, upd_same, pcDrainTodo]
                · simp only [stDrainDone, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stDrainDone, upd_same, pcHoldsClaim] at ht''
                · simp only [stDrainDone, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsClaim] at htok
              · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stDrainDone, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainDone, upd_same] at hp'
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stDrainDone, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainDone, upd_same] at hp'
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stDrainDone, upd_same]
            · have hop' := I.pc.owner_pc t'; unfold pcOwnerProp at hop' ⊢
              simp only [stDrainDone, upd_other _ _ _ _ htt]; exact hop' } }

/-! ### Preservation Lemmas: Group 5 (`free_remote` — ALL 6 atomic transitions!) -/

private theorem inv_frStart {cfg : Config} {s : State} (I : Inv cfg s)
    {t p b origH} (ht : t ≠ 0) (hidle : s.pc t = .idle)
    (hseg : (s.segs (cfg.segOf p)).heap = some origH)
    (hnotOwn : (s.segs (cfg.segOf p)).owner ≠ t)
    (hass : (s.pages p).assigned = true) (hlive : b ∈ (s.pages p).live) :
    Inv cfg (stFrStart t p b origH s) := by
  have hp := I.page.assigned_props p hass
  have hnot_pc : (t, b) ∉ (s.pages p).preCas := fun hm => by
    have := (I.pcas.mem_preCas_iff p t b).mp hm; simp [hidle, pcPreCas] at this
  have hperm : ({ (s.pages p) with live := (s.pages p).live.erase b, preCas := (t, b) :: (s.pages p).preCas } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved, List.map_cons]; exact perm_move_first_to_second hlive
  have helen : ((s.pages p).live.erase b).length = (s.pages p).live.length - 1 := List.length_erase_of_mem hlive
  have hlpos : 0 < (s.pages p).live.length := List.length_pos_of_mem hlive
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stFrStart] at hnone; rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stFrStart, upd_same, hass] at hna
            · simp only [stFrStart, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same]
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, hp.2.2.2.2.2.2.2.2⟩
              change (s.pages p).used = ((s.pages p).live.erase b).length + ((t, b) :: (s.pages p).preCas).length + (s.pages p).threadFree.length
              simp only [List.length_cons]; omega
            · simp only [stFrStart, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same]; exact List.nodup_cons.mpr ⟨hnot_pc, I.pcas.preCas_nodup p⟩
            · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same, List.mem_cons, Prod.mk.injEq]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, true_and]
                have hno : (t, b') ∉ (s.pages p).preCas := fun hm => by
                  have := (I.pcas.mem_preCas_iff p t b').mp hm; simp [hidle, pcPreCas] at this
                simp [hno, eq_comm]
              · simp only [upd_other _ _ _ _ htt, htt, false_and, false_or]; exact I.pcas.mem_preCas_iff p t' b'
            · simp only [stFrStart, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas]
                have hno : (t, b') ∉ (s.pages q).preCas := fun hm => by
                  have := (I.pcas.mem_preCas_iff q t b').mp hm; simp [hidle, pcPreCas] at this
                simp [hno, Ne.symm hqp]
              · simp only [upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b' }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [stFrStart, upd_same]; exact I.claim.mem_remote_props h' p hm
            · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrStart, upd_same] at hp'
            · simp only [stFrStart, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [stFrStart, upd_same]; exact hall p hq
              · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact hall q hq
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFrStart, upd_same, pcHoldsClaim] at htok
            · simp only [stFrStart, upd_other _ _ _ _ htt] at htok
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hc ⊢; simp only [stFrStart, upd_same]; exact hc
                · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact hc
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrStart, upd_same, pcDrainTodo]
                · simp only [stFrStart, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFrStart, upd_same, pcHoldsClaim] at ht''
                · simp only [stFrStart, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            have hc' : (s.pages q).tfClaimed = true := by
              by_cases hqp : q = p
              · rw [hqp] at hc ⊢; simpa [stFrStart, upd_same] using hc
              · simpa [stFrStart, upd_other _ _ _ _ hqp] using hc
            rcases I.claim.claimed_source q hc' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stFrStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsClaim] at htok
              · simp only [stFrStart, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrStart, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrStart, upd_same] at hp'
            · simp only [stFrStart, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [stFrStart, upd_same, pcFreeRemoteOrigHeap] at hfr
              obtain ⟨rfl, rfl⟩ := hfr; exact ⟨ht, hseg, hnotOwn, by simp [stFrStart, upd_same, hass]⟩
            · simp only [stFrStart, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stFrStart, upd_same]; exact h4
              · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrStart, upd_same] at hp'
            · simp only [stFrStart, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stFrStart, upd_same]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stFrStart, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frCasNoClaim {cfg : Config} {s : State} (I : Inv cfg s)
    {t p b origH} (hpc : s.pc t = .frPreCas p b origH) :
    Inv cfg (stFrCasNoClaim t p b s) := by
  have ⟨ht, hseg, _, hass⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have hp := I.page.assigned_props p hass
  have hmem_pc : (t, b) ∈ (s.pages p).preCas := (I.pcas.mem_preCas_iff p t b).mpr (by simp [pcPreCas, hpc])
  have hpc_len : ((s.pages p).preCas.erase (t, b)).length = (s.pages p).preCas.length - 1 := List.length_erase_of_mem hmem_pc
  have hpc_pos : 0 < (s.pages p).preCas.length := List.length_pos_of_mem hmem_pc
  have hperm : ({ (s.pages p) with threadFree := b :: (s.pages p).threadFree, preCas := (s.pages p).preCas.erase (t, b) } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved]
    exact perm_move_second_to_fourth ((List.perm_cons_erase hmem_pc).symm.map Prod.snd)
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stFrCasNoClaim] at hnone; rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stFrCasNoClaim, upd_same, hass] at hna
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrCasNoClaim, upd_same]
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, hp.2.2.2.2.2.2.2.2⟩
              change (s.pages p).used = (s.pages p).live.length + ((s.pages p).preCas.erase (t, b)).length + (b :: (s.pages p).threadFree).length
              simp only [List.length_cons]; omega
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrCasNoClaim, upd_same]; exact (I.pcas.preCas_nodup p).erase (t, b)
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrCasNoClaim, upd_same]; rw [(I.pcas.preCas_nodup p).mem_erase_iff]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, iff_false, not_and]
                intro hne hm; have := (I.pcas.mem_preCas_iff p t b').mp hm
                simp only [hpc, pcPreCas] at this; exact hne (by rw [this.2])
              · simp only [upd_other _ _ _ _ htt, ne_eq, Prod.mk.injEq, htt, false_and, not_false_eq_true, true_and]
                exact I.pcas.mem_preCas_iff p t' b'
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, iff_false]
                intro hm; have := (I.pcas.mem_preCas_iff q t b').mp hm
                simp only [hpc, pcPreCas] at this; exact hqp this.1.symm
              · simp only [upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b' }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [stFrCasNoClaim, upd_same]; exact I.claim.mem_remote_props h' p hm
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrCasNoClaim, upd_same] at hp'
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [stFrCasNoClaim, upd_same]; exact hall p hq
              · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]; exact hall q hq
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFrCasNoClaim, upd_same, pcHoldsClaim] at htok
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt] at htok
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hc ⊢; simp only [stFrCasNoClaim, upd_same]; exact hc
                · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]; exact hc
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrCasNoClaim, upd_same, pcDrainTodo]
                · simp only [stFrCasNoClaim, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFrCasNoClaim, upd_same, pcHoldsClaim] at ht''
                · simp only [stFrCasNoClaim, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            have hc' : (s.pages q).tfClaimed = true := by
              by_cases hqp : q = p
              · rw [hqp] at hc ⊢; simpa [stFrCasNoClaim, upd_same] using hc
              · simpa [stFrCasNoClaim, upd_other _ _ _ _ hqp] using hc
            rcases I.claim.claimed_source q hc' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsClaim] at htok
              · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrCasNoClaim, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrCasNoClaim, upd_same] at hp'
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stFrCasNoClaim, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stFrCasNoClaim, upd_same]; exact h4
              · simp only [stFrCasNoClaim, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrCasNoClaim, upd_same] at hp'
            · simp only [stFrCasNoClaim, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stFrCasNoClaim, upd_same]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stFrCasNoClaim, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frCasClaim {cfg : Config} {s : State} (I : Inv cfg s)
    {t p b origH} (hpc : s.pc t = .frPreCas p b origH)
    (hfull : (s.pages p).tfFull = true) (hnclaim : (s.pages p).tfClaimed = false) :
    Inv cfg (stFrCasClaim t p b origH s) := by
  have ⟨ht, hseg, hnotOwn, hass⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have hp := I.page.assigned_props p hass
  have hif : (s.pages p).inFull = true := by rw [hp.2.2.2.2.1, hfull]; rfl
  have ⟨hnr_rem, hnr_drain, hnr_tok⟩ := no_claim_when_false I hnclaim
  have hmem_pc : (t, b) ∈ (s.pages p).preCas := (I.pcas.mem_preCas_iff p t b).mpr (by simp [pcPreCas, hpc])
  have hpc_len : ((s.pages p).preCas.erase (t, b)).length = (s.pages p).preCas.length - 1 := List.length_erase_of_mem hmem_pc
  have hpc_pos : 0 < (s.pages p).preCas.length := List.length_pos_of_mem hmem_pc
  have hperm : ({ (s.pages p) with threadFree := b :: (s.pages p).threadFree, tfClaimed := true, preCas := (s.pages p).preCas.erase (t, b) } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved]
    exact perm_move_second_to_fourth ((List.perm_cons_erase hmem_pc).symm.map Prod.snd)
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stFrCasClaim] at hnone; rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [stFrCasClaim, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stFrCasClaim, upd_same, hass] at hna
            · simp only [stFrCasClaim, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrCasClaim, upd_same]
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by simp [hif],
                hperm.nodup_iff.mpr hp.2.2.2.2.2.1, fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.2.1 x), ?_, hp.2.2.2.2.2.2.2.2⟩
              change (s.pages p).used = (s.pages p).live.length + ((s.pages p).preCas.erase (t, b)).length + (b :: (s.pages p).threadFree).length
              simp only [List.length_cons]; omega
            · simp only [stFrCasClaim, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      pcas :=
        { preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrCasClaim, upd_same]; exact (I.pcas.preCas_nodup p).erase (t, b)
            · simp only [stFrCasClaim, upd_other _ _ _ _ hqp]; exact I.pcas.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrCasClaim, upd_same]; rw [(I.pcas.preCas_nodup p).mem_erase_iff]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, iff_false, not_and]
                intro hne hm; have := (I.pcas.mem_preCas_iff p t b').mp hm
                simp only [hpc, pcPreCas] at this; exact hne (by rw [this.2])
              · simp only [upd_other _ _ _ _ htt, ne_eq, Prod.mk.injEq, htt, false_and, not_false_eq_true, true_and]
                exact I.pcas.mem_preCas_iff p t' b'
            · simp only [stFrCasClaim, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, iff_false]
                intro hm; have := (I.pcas.mem_preCas_iff q t b').mp hm
                simp only [hpc, pcPreCas] at this; exact hqp this.1.symm
              · simp only [upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b' }
      claim :=
        { remote_nodup := I.claim.remote_nodup
          mem_remote_props := fun h' q hm => by
            have hne : q ≠ p := fun heq => hnr_rem h' (heq ▸ hm)
            simp only [stFrCasClaim, upd_other _ _ _ _ hne]; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrCasClaim, upd_same] at hp'
            · simp only [stFrCasClaim, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => hnr_drain t' h' (by simp [pcDrainTodo, hp', heq ▸ hq])
              simp only [stFrCasClaim, upd_other _ _ _ _ hne]; exact hall q hq
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok ⊢; simp only [stFrCasClaim, upd_same, pcHoldsClaim] at htok
              subst htok
              refine ⟨by simp [stFrCasClaim, upd_same], hnr_rem, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrCasClaim, upd_same, pcDrainTodo]
                · simp only [stFrCasClaim, upd_other _ _ _ _ ht2]; exact hnr_drain t'' h''
              · by_cases ht2 : t'' = t
                · exact ht2
                · simp only [stFrCasClaim, upd_other _ _ _ _ ht2] at ht''; exact absurd ht'' (hnr_tok t'')
            · simp only [stFrCasClaim, upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => hnr_tok t' (heq ▸ htok)
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨by simp only [stFrCasClaim, upd_other _ _ _ _ hne]; exact hc, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrCasClaim, upd_same, pcDrainTodo]
                · simp only [stFrCasClaim, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp only [stFrCasClaim, upd_same, pcHoldsClaim] at ht''
                  exact absurd ht''.symm hne
                · simp only [stFrCasClaim, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            by_cases hqp : q = p
            · rw [hqp]; right; right; exact ⟨t, by simp [stFrCasClaim, upd_same, pcHoldsClaim]⟩
            · simp only [stFrCasClaim, upd_other _ _ _ _ hqp] at hc
              rcases I.claim.claimed_source q hc with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
              · exact Or.inl h1
              · right; left; refine ⟨t', h', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
                · simp only [stFrCasClaim, upd_other _ _ _ _ htt]; exact hm
              · right; right; refine ⟨t', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at htok; simp [hpc, pcHoldsClaim] at htok
                · simp only [stFrCasClaim, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrCasClaim, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrCasClaim, upd_same] at hp'
            · simp only [stFrCasClaim, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [stFrCasClaim, upd_same, pcFreeRemoteOrigHeap] at hfr
              obtain ⟨rfl, rfl⟩ := hfr; exact ⟨ht, hseg, hnotOwn, by simp [stFrCasClaim, upd_same, hass]⟩
            · simp only [stFrCasClaim, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stFrCasClaim, upd_same]; exact h4
              · simp only [stFrCasClaim, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrCasClaim, upd_same] at hp'
            · simp only [stFrCasClaim, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stFrCasClaim, upd_same]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stFrCasClaim, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frReadHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t p h origH} (hpc : s.pc t = .frReadHeap p origH)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) :
    Inv cfg (stFrReadHeap t p h origH s) := by
  have ⟨ht, hsegOrig, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have hheq : h = origH := by rw [hseg] at hsegOrig; cases hsegOrig; rfl
  refine
    { heap := heapInv_copy I.heap rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      pcas :=
        { preCas_nodup := I.pcas.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stFrReadHeap, upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at this; exact this
            · simp only [stFrReadHeap, upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := I.claim.remote_nodup, mem_remote_props := I.claim.mem_remote_props
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrReadHeap, upd_same] at hp'
            · simp only [stFrReadHeap, upd_other _ _ _ _ htt] at hp'; exact I.claim.drainLoop_props t' h' td hp'
          claim_excl := fun t' q htok => by
            have htok_old : pcHoldsClaim (s.pc t') q := by
              by_cases htt : t' = t
              · rw [htt] at htok ⊢; simpa [stFrReadHeap, upd_same, hpc, pcHoldsClaim] using htok
              · simpa [stFrReadHeap, upd_other _ _ _ _ htt] using htok
            have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok_old
            refine ⟨hc, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
            · by_cases ht2 : t'' = t
              · rw [ht2]; simp [stFrReadHeap, upd_same, pcDrainTodo]
              · simp only [stFrReadHeap, upd_other _ _ _ _ ht2]; exact h2 t'' h''
            · by_cases ht2 : t'' = t
              · rw [ht2] at ht'' ⊢; exact h3 t (by simpa [stFrReadHeap, upd_same, hpc, pcHoldsClaim] using ht'')
              · simp only [stFrReadHeap, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            rcases I.claim.claimed_source q hc with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [stFrReadHeap, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok ⊢; simpa [stFrReadHeap, upd_same, hpc, pcHoldsClaim] using htok
              · simp only [stFrReadHeap, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrReadHeap, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrReadHeap, upd_same] at hp'
            · simp only [stFrReadHeap, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; exact I.pc.fr_props t q oh (by simpa [stFrReadHeap, upd_same, hpc, pcFreeRemoteOrigHeap] using hfr)
            · simp only [stFrReadHeap, upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [stFrReadHeap, upd_same, PC.frPushRemotePage.injEq] at hp'
              obtain ⟨_, rfl, rfl⟩ := hp'; exact hheq
            · simp only [stFrReadHeap, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stFrReadHeap, upd_same]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stFrReadHeap, upd_other _ _ _ _ htt]; exact hop } }

private theorem inv_frPushRemote {cfg : Config} {s : State} (I : Inv cfg s)
    {t p h origH} (hpc : s.pc t = .frPushRemotePage p h origH) :
    Inv cfg (stFrPushRemote t p h s) := by
  have hheq : h = origH := I.pc.push_heap_eq t p h origH hpc
  subst hheq
  have ⟨ht, hseg, _, hass⟩ := I.pc.fr_props t p h (by simp [pcFreeRemoteOrigHeap, hpc])
  have ⟨_, _, halloc, _⟩ := I.seg.owned_props (cfg.segOf p) h hseg
  have ⟨hp_cl, hnr_rem, hnr_drain, huniq_tok⟩ := I.claim.claim_excl t p (by simp [pcHoldsClaim, hpc])
  refine
    { heap :=
        { unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stFrPushRemote, upd_same, halloc] at hua'
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh] at hua' ⊢; exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stFrPushRemote, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero, unowned_empty := I.seg.unowned_empty
          owned_props := fun seg h' hsh => by
            have ⟨h1, h2, h3, h4⟩ := I.seg.owned_props seg h' hsh
            by_cases hhh : h' = h
            · rw [hhh] at h3 h4 ⊢; simp only [stFrPushRemote, upd_same]; exact ⟨h1, h2, h3, h4⟩
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact ⟨h1, h2, h3, h4⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stFrPushRemote, upd_same]; exact I.seg.heap_segs_nodup h
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stFrPushRemote, upd_same]; exact I.seg.mem_heap_segs_iff h seg
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup, mem_registry_iff := I.seg.mem_registry_iff
          registered_iff_mapped := I.seg.registered_iff_mapped }
      page := pageBlockInv_copy I.page rfl
      pcas :=
        { preCas_nodup := I.pcas.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stFrPushRemote, upd_same, pcPreCas]
              have := I.pcas.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at this; exact this
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact I.pcas.mem_preCas_iff q t' b }
      claim :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stFrPushRemote, upd_same]
              exact List.nodup_cons.mpr ⟨hnr_rem h, I.claim.remote_nodup h⟩
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact I.claim.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            by_cases hhh : h' = h
            · rw [hhh] at hm ⊢; simp only [stFrPushRemote, upd_same, List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact ⟨hass, hseg, hp_cl⟩
              · exact I.claim.mem_remote_props h q hm'
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh] at hm; exact I.claim.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushRemote, upd_same] at hp'
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.claim.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have ⟨ha, hsh, hc, hnr⟩ := hall q hq
              refine ⟨ha, hsh, hc, ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hnr ⊢; simp only [stFrPushRemote, upd_same, List.mem_cons, not_or]
                exact ⟨fun heq => hnr_drain t' h (by simp [pcDrainTodo, hp', hhh, heq ▸ hq]), hnr⟩
              · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact hnr
          claim_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFrPushRemote, upd_same, pcHoldsClaim] at htok
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => htt (huniq_tok t' (heq ▸ htok))
              have ⟨hc, h1, h2, h3⟩ := I.claim.claim_excl t' q htok
              refine ⟨hc, fun h' => ?_, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hhh : h' = h
                · rw [hhh]; simp only [stFrPushRemote, upd_same, List.mem_cons, not_or]; exact ⟨hne, h1 h⟩
                · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact h1 h'
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrPushRemote, upd_same, pcDrainTodo]
                · simp only [stFrPushRemote, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFrPushRemote, upd_same, pcHoldsClaim] at ht''
                · simp only [stFrPushRemote, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          claimed_source := fun q hc => by
            by_cases hqp : q = p
            · rw [hqp]; left; exact ⟨h, by simp [stFrPushRemote, upd_same]⟩
            · rcases I.claim.claimed_source q hc with ⟨h', hm⟩ | ⟨t', h', hm⟩ | ⟨t', htok⟩
              · left; refine ⟨h', ?_⟩
                by_cases hhh : h' = h
                · rw [hhh] at hm ⊢; simp [stFrPushRemote, upd_same, hm]
                · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact hm
              · right; left; refine ⟨t', h', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
                · simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact hm
              · right; right; refine ⟨t', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at htok; simp only [hpc, pcHoldsClaim] at htok; exact absurd htok.symm hqp
                · simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrPushRemote, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushRemote, upd_same] at hp'
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stFrPushRemote, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushRemote, upd_same] at hp'
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp [stFrPushRemote, upd_same]
            · have hop := I.pc.owner_pc t'; unfold pcOwnerProp at hop ⊢
              simp only [stFrPushRemote, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | unfullWait h' q => simp only [hp'] at hop ⊢; exact ⟨owns_lists hop.1 rfl rfl rfl, hop.2⟩
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact owns_lists hop rfl rfl rfl
              | _ => trivial } }

/-! ### Master Inductive Step & Reachability Theorem -/

/-- Every transition of commit `75cce172b` (`PackedMode.fixed`) preserves `Inv cfg`. -/
theorem inv_step {cfg : Config} {s s' : State} (I : Inv cfg s) (hstep : Step cfg .fixed s s') :
    Inv cfg s' := by
  cases hstep with
  | createHeap _ _ _ ht hidle hunalloc => exact inv_createHeap I ht hidle hunalloc
  | abandonHeap _ _ _ ht hidle hown => exact inv_abandonHeap I ht hidle hown
  | adoptHeap _ _ _ ht hidle hab => exact inv_adoptHeap I ht hidle hab
  | allocFreshSegment _ _ _ _ _ _ hown hunmapped => exact inv_allocFreshSegment I hown hunmapped
  | takeSegmentFromPool _ _ _ _ _ _ hown hpool => exact inv_takeSegmentFromPool I hown hpool
  | poolEmptySegment _ _ _ _ _ _ _ hseg hempty => exact inv_poolEmptySegment I hseg hempty
  | purgePage _ _ _ _ _ _ _ _ hunassigned => exact inv_purgePage I hunassigned
  | purgePooledSegment _ _ _ _ _ hpool => exact inv_purgePooledSegment I hpool
  | allocPage _ _ _ _ _ _ hidle hown hseg hunassigned => exact inv_allocPage I hidle hown hseg hunassigned
  | extendFree _ _ _ _ _ _ hidle hown hseg hass _ hfree _ hkle => exact inv_extendFree I hidle hown hseg hass hfree hkle
  | settle _ _ _ _ _ _ hidle hown hseg hass _ hn => exact inv_settle I hidle hown hseg hass hn
  | allocFast _ _ _ _ _ _ _ hidle hown hseg hass _ hfree => exact inv_allocFast I hidle hown hseg hass hfree
  | takeRemote _ _ _ _ _ hidle hown hseg hass _ hfree _ => exact inv_takeRemote I hidle hown hseg hass hfree
  | markFullWin _ _ _ _ _ hidle hown hseg hass _ _ _ _ => exact inv_markFullWin I hidle hown hseg hass
  | freeLocalNotFull _ _ _ _ _ _ hidle hown hseg _ hass _ hlive => exact inv_freeLocalNotFull I hidle hown hseg hass hlive
  | freeLocalFullStart _ _ _ _ _ ht hidle hown hseg _ hass hfull hlive => exact inv_freeLocalFullStart I ht hidle hown hseg hass hfull hlive
  | unfullClearWin _ _ _ _ hpc hnclaim => exact inv_unfullClearWin I hpc hnclaim
  | unfullAlreadyClaimed _ _ _ _ hpc hclaim => exact inv_unfullAlreadyClaimed I hpc hclaim
  | sweepUnfullWin _ _ _ _ _ hidle hown hseg hass _ _ hnclaim => exact inv_sweepUnfullWin I hidle hown hseg hass hnclaim
  | sweepUnfullClaimed _ _ _ _ _ hidle hown hseg hass hfull _ hclaim => exact inv_sweepUnfullClaimed I hidle hown hseg hass hfull hclaim
  | reclaimPage _ _ _ _ _ hidle hown hseg hass hempty hguard =>
    exact inv_reclaimPage_fixed I hidle hown hseg hass hempty (hguard rfl)
  | drainStart _ _ _ ht hidle hown => exact inv_drainStart I ht hidle hown
  | drainStep _ _ _ _ _ hpc => exact inv_drainStep I hpc
  | drainDone _ _ _ hpc => exact inv_drainDone I hpc
  | frStart _ _ _ _ _ ht hidle hseg hnotOwn hass hlive => exact inv_frStart I ht hidle hseg hnotOwn hass hlive
  | frCasNoClaim _ _ _ _ _ hpc _ => exact inv_frCasNoClaim I hpc
  | frCasClaim _ _ _ _ _ hpc hfull hnclaim => exact inv_frCasClaim I hpc hfull hnclaim
  | frReadHeap _ _ _ _ _ hpc hseg => exact inv_frReadHeap I hpc hseg
  | frReadHeapNull t p origH _ hpc hseg =>
    have ⟨_, hsegOrig, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
    rw [hseg] at hsegOrig; cases hsegOrig
  | frPushRemote _ _ _ _ _ hpc => exact inv_frPushRemote I hpc

theorem inv_reachable {cfg : Config} {s : State} (hr : Reachable cfg .fixed s) : Inv cfg s := by
  induction hr with
  | init => exact inv_init cfg
  | step _ hstep ih => exact inv_step ih hstep

end InductiveInvariant

/-!
## Part 5: Main Safety & No-Lost-Wakeup Theorems (Zero `sorry`, Standard Axioms Only)
-/

section SafetyTheorems

/-- **Theorem 1 (No Page UAF / No Reassignment Under `free_remote` / No Null-Heap Dereference):**
    In every reachable state of `75cce172b` (`PackedMode.fixed`):
    1. Every thread executing `free_remote` on page `p` (started on heap `origH`) sees `p` still
       assigned, still belonging to `origH`, and not owned by `t`.
    2. No thread ever reaches `frNullHeapFault` (`(*seg).heap == null` at L995).
    3. `drain_remote_pages` only ever drains assigned pages belonging to its own heap `h`. -/
theorem packed_no_page_uaf {cfg : Config} {s : State} (hr : Reachable cfg .fixed s) :
    (∀ t p origH, pcFreeRemoteOrigHeap (s.pc t) p origH →
      (s.pages p).assigned = true ∧
      (s.segs (cfg.segOf p)).heap = some origH ∧
      (s.segs (cfg.segOf p)).owner ≠ t) ∧
    (∀ t p h, s.pc t ≠ .frNullHeapFault p h) ∧
    (∀ t h p rest, s.pc t = .drainLoop h (p :: rest) →
      (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h) := by
  have I := inv_reachable hr
  refine ⟨fun t p origH hfr => ?_, I.pc.no_null_fault, fun t h p rest hpc => ?_⟩
  · have ⟨_, hseg, hown, hass⟩ := I.pc.fr_props t p origH hfr
    exact ⟨hass, hseg, hown⟩
  · have ⟨_, hall⟩ := I.claim.drainLoop_props t h (p :: rest) hpc
    have ⟨ha, hseg, _, _⟩ := hall p (List.mem_cons_self ..)
    exact ⟨ha, hseg⟩

/-- **Theorem 2 (Block Partition / No Double-Alloc / No Lost Blocks):**
    In every reachable state, for every assigned page `p`:
    1. Every block index `b < pg.cap` lies in at least one and at most one of the 4 disjoint sets
       `live`, `preCas.map Prod.snd`, `free`, `threadFree`, `[bump, cap)`, with zero duplicates.
    2. Exact conservation equations hold:
       - `pg.used = pg.live.length + pg.preCas.length + pg.threadFree.length`
       - `pg.used + pg.free.length = pg.bump`
       - `pg.used + pg.free.length + (pg.cap - pg.bump) = pg.cap`. -/
theorem packed_block_partition_and_conservation {cfg : Config} {s : State}
    (hr : Reachable cfg .fixed s) {p : PageId} (hass : (s.pages p).assigned = true) :
    let pg := s.pages p
    pg.carved.Nodup ∧
    (∀ b, b ∈ pg.carved ↔ b < pg.bump) ∧
    (∀ b, b < pg.cap →
      (b ∈ pg.live ∨ b ∈ pg.preCas.map Prod.snd ∨ b ∈ pg.free ∨ b ∈ pg.threadFree ∨ pg.bump ≤ b)) ∧
    (∀ b, b ∈ pg.live → b ∉ pg.preCas.map Prod.snd ∧ b ∉ pg.free ∧ b ∉ pg.threadFree ∧ b < pg.bump) ∧
    (∀ b, b ∈ pg.free → b ∉ pg.threadFree ∧ b ∉ pg.preCas.map Prod.snd ∧ b < pg.bump) ∧
    (∀ b, b ∈ pg.threadFree → b ∉ pg.preCas.map Prod.snd ∧ b < pg.bump) ∧
    pg.used = pg.live.length + pg.preCas.length + pg.threadFree.length ∧
    pg.used + pg.free.length = pg.bump ∧
    pg.used + pg.free.length + (pg.cap - pg.bump) = pg.cap := by
  have I := inv_reachable hr
  have hp := I.page.assigned_props p hass
  obtain ⟨_, _, hle, _, _, hnd, hcov, hused, hbump⟩ := hp
  dsimp only
  have hnd1 : (((s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).free) ++ (s.pages p).threadFree).Nodup := hnd
  have ⟨hnd2, _, hdisj_tf⟩ := List.nodup_append.mp hnd1
  have ⟨hnd3, _, hdisj_fr⟩ := List.nodup_append.mp hnd2
  have ⟨_, _, hdisj_pc⟩ := List.nodup_append.mp hnd3
  refine ⟨hnd, hcov, ?_, ?_, ?_, ?_, hused, hbump, by omega⟩
  · intro b hb
    cases Nat.lt_or_ge b (s.pages p).bump with
    | inl hlt =>
      have hm := (hcov b).mpr hlt
      simp only [PageState.carved, List.mem_append] at hm
      rcases hm with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    | inr hge => exact Or.inr (Or.inr (Or.inr (Or.inr hge)))
  · intro b hb
    have hlt := (hcov b).mp (by simp [PageState.carved, hb])
    refine ⟨fun hm => hdisj_pc b hb b hm rfl,
            fun hm => hdisj_fr b (List.mem_append_left _ hb) b hm rfl,
            fun hm => hdisj_tf b (List.mem_append_left _ (List.mem_append_left _ hb)) b hm rfl,
            hlt⟩
  · intro b hb
    have hlt := (hcov b).mp (by simp [PageState.carved, hb])
    refine ⟨fun hm => hdisj_tf b (List.mem_append_right _ hb) b hm rfl,
            fun hm => hdisj_fr b (List.mem_append_right _ hm) b hb rfl,
            hlt⟩
  · intro b hb
    have hlt := (hcov b).mp (by simp [PageState.carved, hb])
    exact ⟨fun hm => hdisj_tf b (List.mem_append_left _ (List.mem_append_right _ hm)) b hb rfl, hlt⟩

/-- **Theorem 3 (Queue, `remote_next` Data-Race Freedom, Zero Lost Wakeups, Abandon/Adopt & Segment-Pool Safety):**
    In every reachable state of `75cce172b`:
    1. Every heap's `remote_pages` has `Nodup`, and no page appears on two heaps' stacks.
    2. Every page on `h.remote_pages` is assigned, belongs to `h`, and has `tfClaimed = true`.
    3. At most one thread holds the `TF_CLAIMED` token for any page `p` (`remote_next` race-free!).
    4. Exact 3-way exclusive `TF_CLAIMED` ownership (`remotePages` ⊔ `drainLoop` ⊔ `pcHoldsClaim`).
    5. **Zero stranded full pages / zero lost wakeups:** `(s.pages p).inFull = ((s.pages p).tfFull || (s.pages p).tfClaimed)`
       and `(s.pages p).inBinQueue = ((s.pages p).assigned && !(s.pages p).inFull)` — every full
       page off its bin queue is EITHER armed with `TF_FULL` for the next remote free OR already
       claimed (`TF_CLAIMED`) for `drain_remote_pages`!
    6. Zero leaked segments across `abandonedHeaps`, `segmentPool`, `registry`, and `h.segments`. -/
theorem packed_queue_and_handoff_safety {cfg : Config} {s : State} (hr : Reachable cfg .fixed s) :
    (∀ h, (s.heaps h).remotePages.Nodup) ∧
    (∀ h1 h2 p, p ∈ (s.heaps h1).remotePages → p ∈ (s.heaps h2).remotePages → h1 = h2) ∧
    (∀ h p, p ∈ (s.heaps h).remotePages →
      (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧ (s.pages p).tfClaimed = true) ∧
    (∀ t1 t2 p, pcHoldsClaim (s.pc t1) p → pcHoldsClaim (s.pc t2) p → t1 = t2) ∧
    (∀ p, (s.pages p).tfClaimed = true ↔
      (∃ h, p ∈ (s.heaps h).remotePages) ∨
      (∃ t h, p ∈ pcDrainTodo (s.pc t) h) ∨
      (∃ t, pcHoldsClaim (s.pc t) p)) ∧
    (∀ p, (s.pages p).inFull = ((s.pages p).tfFull || (s.pages p).tfClaimed)) ∧
    (∀ p, (s.pages p).inBinQueue = ((s.pages p).assigned && !(s.pages p).inFull)) ∧
    (s.abandonedHeaps.Nodup ∧ s.segmentPool.Nodup ∧ s.registry.Nodup) ∧
    (∀ seg, (s.segs seg).mapped = true →
      seg ∈ s.registry ∧
      ((seg ∈ s.segmentPool ∧ ∀ h, seg ∉ (s.heaps h).segments) ∨
       (∃ h, seg ∈ (s.heaps h).segments ∧ seg ∉ s.segmentPool ∧
         ∀ h', seg ∈ (s.heaps h').segments → h' = h))) := by
  have I := inv_reachable hr
  refine ⟨I.claim.remote_nodup, ?_, I.claim.mem_remote_props, ?_, ?_, ?_, ?_,
    ⟨I.heap.abandoned_nodup, I.seg.pool_nodup, I.seg.registry_nodup⟩, ?_⟩
  · intro h1 h2 p hm1 hm2
    have ⟨_, hs1, _⟩ := I.claim.mem_remote_props h1 p hm1
    have ⟨_, hs2, _⟩ := I.claim.mem_remote_props h2 p hm2
    rw [hs1] at hs2; cases hs2; rfl
  · intro t1 t2 p h1 h2
    exact ((I.claim.claim_excl t1 p h1).2.2.2 t2 h2).symm
  · intro p
    constructor
    · exact I.claim.claimed_source p
    · rintro (⟨h, hm⟩ | ⟨t, h, hm⟩ | ⟨t, htok⟩)
      · exact (I.claim.mem_remote_props h p hm).2.2
      · cases hpc : s.pc t with
        | drainLoop h1 todo =>
          simp only [pcDrainTodo, hpc] at hm
          by_cases heq : h1 = h
          · subst heq; simp only [↓reduceIte] at hm
            exact ((I.claim.drainLoop_props t h1 todo hpc).2 p hm).2.2.1
          · simp only [heq, ↓reduceIte] at hm; cases hm
        | _ => simp [pcDrainTodo, hpc] at hm
      · exact (I.claim.claim_excl t p htok).1
  · intro p
    cases ha : (s.pages p).assigned with
    | false =>
      have hu := I.page.unassigned_zero p ha
      simp [hu.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.1]
    | true => exact (I.page.assigned_props p ha).2.2.2.2.1
  · intro p
    cases ha : (s.pages p).assigned with
    | false =>
      have hu := I.page.unassigned_zero p ha
      simp [hu.2.2.2.2.2.2.2.2.2.2]
    | true =>
      have hp := I.page.assigned_props p ha
      simp [hp.2.2.2.1]
  · intro seg hmap
    have hreg : (s.segs seg).registered = true := by rw [I.seg.registered_iff_mapped seg, hmap]
    refine ⟨(I.seg.mem_registry_iff seg).mpr hreg, ?_⟩
    cases hh : (s.segs seg).heap with
    | none =>
      left
      refine ⟨(I.seg.mem_pool_iff seg).mpr ⟨hmap, hh⟩, fun h hm => ?_⟩
      have := (I.seg.mem_heap_segs_iff h seg).mp hm; rw [hh] at this; cases this
    | some h =>
      right
      refine ⟨h, (I.seg.mem_heap_segs_iff h seg).mpr hh, ?_, fun h' hm' => ?_⟩
      · intro hp; have := ((I.seg.mem_pool_iff seg).mp hp).2; rw [hh] at this; cases this
      · have := (I.seg.mem_heap_segs_iff h' seg).mp hm'; rw [hh] at this; cases this; rfl

/-- **Theorem 4 (Purge Safety — `purge_segment` / `give_back` / `MADV_DONTNEED`):**
    In every reachable state, no purged page is assigned, holds any blocks, or is touched by
    `free_remote`. -/
theorem packed_purge_safety {cfg : Config} {s : State} (hr : Reachable cfg .fixed s)
    {p : PageId} (hpurged : (s.pages p).purged = true) :
    (s.pages p).assigned = false ∧
    (s.pages p).used = 0 ∧
    (s.pages p).live = [] ∧
    (s.pages p).threadFree = [] ∧
    (∀ t, ¬pcInFreeRemote (s.pc t) p) := by
  have I := inv_reachable hr
  have hna : (s.pages p).assigned = false := by
    cases ha : (s.pages p).assigned with
    | false => rfl
    | true =>
      have hnp := (I.page.assigned_props p ha).1
      rw [hpurged] at hnp; cases hnp
  have hu := I.page.unassigned_zero p hna
  have hq := page_unassigned_quiescent I hna
  exact ⟨hna, hu.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.1, hq.1⟩

/-- **Theorem 5 (what is given back is nobody's until `alloc_page`):**
    In every reachable state, no block of a purged page is anywhere: none is handed out, on one of its lists, or in the
    hands of a thread that frees it, and the page is on no heap's remote page stack, nor on one that a thread is taking
    apart. And whatever step any thread takes, the page stays as it is, unless its heap's owner, between two operations,
    gives it a bin again (`alloc_page`), and then its blocks come from its start.

    So nothing reads or writes the memory from the purge until `alloc_page`: when the system takes it, and whether it
    comes back zeroed (`MADV_DONTNEED`) or perhaps as it was (`MADV_FREE`), can't be told. -/
theorem packed_purged_page_untouched {cfg : Config} {s : State} (hr : Reachable cfg .fixed s)
    {p : PageId} (hpurged : (s.pages p).purged = true) :
    ((s.pages p).carved = [] ∧ (∀ t, ¬pcInFreeRemote (s.pc t) p) ∧
      (∀ h, p ∉ (s.heaps h).remotePages) ∧ ∀ t h, p ∉ pcDrainTodo (s.pc t) h) ∧
    ∀ s', Step cfg .fixed s s' → s'.pages p = s.pages p ∨
      ∃ t h bin, s.pc t = .idle ∧ s.owns t h ∧
        (s.segs (cfg.segOf p)).heap = some h ∧ s' = stAllocPage cfg p bin s ∧
        (s'.pages p).bump = 0 ∧ (s'.pages p).carved = [] := by
  have I := inv_reachable hr
  have hna := (packed_purge_safety hr hpurged).1
  have hu := I.page.unassigned_zero p hna
  have hq := page_unassigned_quiescent I hna
  have other : ∀ q, (s.pages q).assigned = true → ∀ v, upd s.pages q v p = s.pages p := by
    intro q hass v
    exact upd_other _ _ _ _ (fun h => by rw [h, hass] at hna; cases hna)
  have same : ({ (s.pages p) with purged := true } : PageState) = s.pages p := by
    rw [← hpurged]
  refine ⟨⟨by simp [PageState.carved, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1],
    hq.1, hq.2.1, hq.2.2⟩, fun s' hstep => ?_⟩
  cases hstep with
  | allocPage t h q bin _ ht hidle hown hseg hunassigned =>
    by_cases hqp : p = q
    · subst hqp
      exact .inr ⟨t, h, bin, hidle, hown, hseg, rfl, by simp [stAllocPage], by simp [stAllocPage, PageState.carved]⟩
    · exact .inl (upd_other _ _ _ _ hqp)
  | purgePage t h q _ ht hidle hown hseg hunassigned =>
    refine .inl ?_
    by_cases hqp : p = q
    · subst hqp; simp only [stPurgePage, upd_same]; exact same
    · exact upd_other _ _ _ _ hqp
  | purgePooledSegment t seg _ ht hidle hpool =>
    refine .inl ?_
    simp only [stPurgePooledSegment]
    split
    · exact same
    · rfl
  | createHeap => exact .inl rfl
  | abandonHeap => exact .inl rfl
  | adoptHeap => exact .inl rfl
  | allocFreshSegment => exact .inl rfl
  | takeSegmentFromPool => exact .inl rfl
  | poolEmptySegment => exact .inl rfl
  | drainStart => exact .inl rfl
  | drainDone => exact .inl rfl
  | frReadHeap => exact .inl rfl
  | frReadHeapNull => exact .inl rfl
  | frPushRemote => exact .inl rfl
  | extendFree t h q k _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | allocFast t h q b bs _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | takeRemote t h q _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | settle t h q n _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | markFullWin t h q _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | freeLocalNotFull t h q b _ ht hidle hown hseg hsegOwn hass => exact .inl (other q hass _)
  | freeLocalFullStart t h q b _ ht hidle hown hseg hsegOwn hass => exact .inl (other q hass _)
  | sweepUnfullWin t h q _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | sweepUnfullClaimed t h q _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | reclaimPage t h q _ ht hidle hown hseg hass => exact .inl (other q hass _)
  | frStart t q b oh _ ht hidle hseg hnotOwn hass => exact .inl (other q hass _)
  | unfullClearWin t h q _ hpc =>
    have := I.pc.owner_pc t
    simp only [pcOwnerProp, hpc] at this
    exact .inl (other q this.2.2.1 _)
  | unfullAlreadyClaimed t h q _ hpc =>
    have := I.pc.owner_pc t
    simp only [pcOwnerProp, hpc] at this
    exact .inl (other q this.2.2.1 _)
  | drainStep t h q rest _ hpc =>
    exact .inl (other q ((I.claim.drainLoop_props t h _ hpc).2 q (by simp)).1 _)
  | frCasNoClaim t q b oh _ hpc =>
    exact .inl (other q (I.pc.fr_props t q oh (by simp [pcFreeRemoteOrigHeap, hpc])).2.2.2 _)
  | frCasClaim t q b oh _ hpc =>
    exact .inl (other q (I.pc.fr_props t q oh (by simp [pcFreeRemoteOrigHeap, hpc])).2.2.2 _)

/-- **How `settles` sees which blocks are free, by how they begin.** A free block begins as one (`hf`): with null or with the address of a block of the page. So where as many begin so as are
    free (`hc`), these are the free ones. (Else `settles` goes by the page's two lists.) -/
theorem free_as_they_begin {free begins : Nat → Bool} {n : Nat}
    (hf : ∀ i, i < n → free i = true → begins i = true)
    (hc : ((List.range n).filter begins).length = ((List.range n).filter free).length)
    {i : Nat} (hi : i < n) : begins i = free i := by
  have hle : ∀ l : List Nat, (∀ i ∈ l, i < n) →
      (l.filter free).length ≤ (l.filter begins).length ∧
      ((l.filter begins).length = (l.filter free).length → ∀ i ∈ l, begins i = free i) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨Nat.le_refl _, fun _ _ h => absurd h List.not_mem_nil⟩
    | cons a l ih =>
      intro hl
      have ⟨h1, h2⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
      have ha := hf a (hl a List.mem_cons_self)
      cases hb : begins a <;> cases hfr : free a
      · simp only [List.filter_cons, hb, hfr]
        refine ⟨h1, fun h i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [hb, hfr]
        · exact h2 h i hi
      · rw [ha hfr] at hb; cases hb
      · simp only [List.filter_cons, hb, hfr, List.length_cons, ite_true]
        refine ⟨Nat.le_succ_of_le h1, fun h => ?_⟩
        have h1 := h1
        simp only [Bool.false_eq_true, ite_false] at h h1
        omega
      · simp only [List.filter_cons, hb, hfr, List.length_cons, ite_true]
        refine ⟨Nat.succ_le_succ h1, fun h i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [hb, hfr]
        · exact h2 (Nat.succ.inj h) i hi
  exact (hle (List.range n) fun i h => List.mem_range.mp h).2 hc i (List.mem_range.mpr hi)

/-- **When `settles` needs no more than one look.** The blocks of a page begin at `start` and have `size` bytes each, and they were used up to `upTo`. Where one in use (`last`) ends behind the
    place at which the last of the system's whole pages before `upTo` begins, that page doesn't go back, and none before it: of what lies behind `last` no page is whole (`whole_pages`). -/
theorem no_whole_page_behind {start size page upTo last : Nat} (hp : 0 < page) (hs : 0 < size)
    (hl : (upTo / page * page - page - start) / size ≤ last) :
    upTo / page * page ≤ (start + (last + 1) * size + (page - 1)) / page * page := by
  have h1 : upTo / page * page - page - start < (last + 1) * size :=
    (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_of_le hl)
  refine Nat.mul_le_mul_right page ((Nat.le_div_iff_mul_le hp).mpr ?_)
  omega

/-- **Theorem 6 (what is given back of a page in use is nobody's until `extend_free` or `alloc_page`):**
    In every reachable state, no block behind `bump` is anywhere: none is handed out, on one of the page's lists, or in the hands of a thread that frees it. And while the memory there is
    given back, whatever step any thread takes, it stays so and the page's blocks end where they did, or before, unless the heap's owner, between two operations, takes blocks from there
    again (`extend_free`) or gives the page a bin (`alloc_page`): both ask the system for the memory first.

    So nothing reads or writes it in between, and nobody can tell what it held. -/
theorem packed_purged_rest_untouched {cfg : Config} {s : State} (hr : Reachable cfg .fixed s)
    {p : PageId} (hrest : (s.pages p).restPurged = true) :
    (∀ b, (s.pages p).bump ≤ b → b ∉ (s.pages p).carved) ∧
    ∀ s', Step cfg .fixed s s' →
      ((s'.pages p).restPurged = true ∧ (s'.pages p).bump ≤ (s.pages p).bump) ∨
      ∃ t h, s.pc t = .idle ∧ s.owns t h ∧ (s.segs (cfg.segOf p)).heap = some h ∧
        ((∃ bin, s' = stAllocPage cfg p bin s) ∨ ∃ k, s' = stExtendFree p k s) := by
  have I := inv_reachable hr
  have hcov : ∀ q b, b ∈ (s.pages q).carved → b < (s.pages q).bump := by
    intro q b hb
    cases ha : (s.pages q).assigned with
    | true => exact ((I.page.assigned_props q ha).2.2.2.2.2.2.1 b).mp hb
    | false =>
      have hu := I.page.unassigned_zero q ha
      simp [PageState.carved, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1] at hb
  -- a step that changes one page, and neither its rest's memory nor, but to an earlier one, its end
  have one : ∀ q v, v.restPurged = (s.pages q).restPurged → v.bump ≤ (s.pages q).bump →
      (upd s.pages q v p).restPurged = true ∧ (upd s.pages q v p).bump ≤ (s.pages p).bump := by
    intro q v hv hb
    by_cases hqp : p = q
    · subst hqp; rw [upd_same]; exact ⟨hv ▸ hrest, hb⟩
    · rw [upd_other _ _ _ _ hqp]; exact ⟨hrest, Nat.le_refl _⟩
  have none : (s.pages p).restPurged = true ∧ (s.pages p).bump ≤ (s.pages p).bump := ⟨hrest, Nat.le_refl _⟩
  refine ⟨fun b hb hm => Nat.not_lt.mpr hb (hcov p b hm), fun s' hstep => ?_⟩
  cases hstep with
  | allocPage t h q bin _ ht hidle hown hseg hunassigned =>
    by_cases hqp : p = q
    · subst hqp; exact .inr ⟨t, h, hidle, hown, hseg, .inl ⟨bin, rfl⟩⟩
    · refine .inl ?_; simp only [stAllocPage]; rw [upd_other _ _ _ _ hqp]; exact none
  | extendFree t h q k _ ht hidle hown hseg hass =>
    by_cases hqp : p = q
    · subst hqp; exact .inr ⟨t, h, hidle, hown, hseg, .inr ⟨k, rfl⟩⟩
    · refine .inl ?_; simp only [stExtendFree]; rw [upd_other _ _ _ _ hqp]; exact none
  | settle t h q n _ ht hidle hown hseg hass _ hn =>
    refine .inl ?_
    by_cases hqp : p = q
    · subst hqp
      simp only [stSettle, upd_same, doSettle, hrest, Bool.true_or, true_and]
      rcases hn with h | h
      · exact h ▸ upToLast_le _ _
      · exact h ▸ Nat.le_refl _
    · simp only [stSettle]; rw [upd_other _ _ _ _ hqp]; exact none
  | purgePooledSegment t seg _ ht hidle hpool =>
    refine .inl ?_; simp only [stPurgePooledSegment]; split <;> exact none
  | createHeap => exact .inl none
  | abandonHeap => exact .inl none
  | adoptHeap => exact .inl none
  | allocFreshSegment => exact .inl none
  | takeSegmentFromPool => exact .inl none
  | poolEmptySegment => exact .inl none
  | drainStart => exact .inl none
  | drainDone => exact .inl none
  | frReadHeap => exact .inl none
  | frReadHeapNull => exact .inl none
  | frPushRemote => exact .inl none
  | purgePage => exact .inl (one _ _ rfl (Nat.le_refl _))
  | allocFast => exact .inl (one _ _ rfl (Nat.le_refl _))
  | takeRemote => exact .inl (one _ _ rfl (Nat.le_refl _))
  | markFullWin => exact .inl (one _ _ rfl (Nat.le_refl _))
  | freeLocalNotFull => exact .inl (one _ _ rfl (Nat.le_refl _))
  | freeLocalFullStart => exact .inl (one _ _ rfl (Nat.le_refl _))
  | sweepUnfullWin => exact .inl (one _ _ rfl (Nat.le_refl _))
  | sweepUnfullClaimed => exact .inl (one _ _ rfl (Nat.le_refl _))
  | reclaimPage => exact .inl (one _ _ rfl (Nat.zero_le _))
  | frStart => exact .inl (one _ _ rfl (Nat.le_refl _))
  | unfullClearWin => exact .inl (one _ _ rfl (Nat.le_refl _))
  | unfullAlreadyClaimed => exact .inl (one _ _ rfl (Nat.le_refl _))
  | drainStep => exact .inl (one _ _ rfl (Nat.le_refl _))
  | frCasNoClaim => exact .inl (one _ _ rfl (Nat.le_refl _))
  | frCasClaim => exact .inl (one _ _ rfl (Nat.le_refl _))

end SafetyTheorems

/-!
## Axiom Verification (`#print axioms`)
-/

#print axioms tfFull_packWord
#print axioms tfClaimed_packWord
#print axioms tfCount_packWord
#print axioms tfOff_packWord
#print axioms packWord_fits_u32
#print axioms tfHead_packWord_some
#print axioms tfHead_packWord_zero
#print axioms packWord_take_remote
#print axioms packWord_clear_flags
#print axioms packWord_clear_full
#print axioms packWord_mark_full
#print axioms packWord_free_remote_push
#print axioms taken_is_meant
#print axioms bug_the_header_goes_back
#print axioms bug_packed_without_claim_guard_uaf
#print axioms bug_packed_without_claim_guard_cross_heap
#print axioms packed_no_page_uaf
#print axioms packed_block_partition_and_conservation
#print axioms packed_queue_and_handoff_safety
#print axioms packed_purge_safety
#print axioms packed_purged_page_untouched
#print axioms packed_purged_rest_untouched
#print axioms free_as_they_begin
#print axioms no_whole_page_behind
#print axioms SizeClasses.binOf_lt_nbins
#print axioms SizeClasses.binOf_covers
#print axioms SizeClasses.binOf_minimal
#print axioms SizeClasses.binSize_last
#print axioms SizeClasses.binSize_dvd_8
#print axioms SizeClasses.binSize_binOf_dvd
#print axioms SizeClasses.rustAlloc_routing_and_alignment
#print axioms SizeClasses.blockAddr_bounds
#print axioms SizeClasses.segmentOf_blockAddr
#print axioms SizeClasses.pageIdxOf_blockAddr
#print axioms SizeClasses.blockAddr_aligned
#print axioms SizeClasses.blocks_in_page_disjoint
#print axioms SizeClasses.pages_in_seg_disjoint

end AllocPackedProtocol
