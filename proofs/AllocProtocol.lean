/-!
# Formal Verification of the `slean-rt-core` Lock-Free Small-Object Allocator

Target source: `engines/slean-rt-core/src/alloc.rs` (spec 003 FR24 / DEC-9, spec 010 FR4).
Pure Lean 4 (`Init` only — zero Mathlib dependency, zero `sorry`, standard axioms only).

## Scope (100% of `alloc.rs`'s real algorithmic logic)

1. **Part 1 — Size-class, alignment, and pointer-bitmask arithmetic** (`alloc.rs:L21-50, L411-421,
   L538-550, L588-597, L1960-1972`):
   Exact Lean definitions of `bin_of`, `bin_size`, `segment_of`, `page_of`, `from_heap`,
   `heap_size`, and block address layout, with formal proofs of coverage, minimality, 8/16-byte
   alignment, page/segment bounds, pairwise block non-overlap, exact pointer-to-segment and
   pointer-to-page inversion, and `RustAlloc::{alloc, dealloc, realloc}` routing agreement.

2. **Part 2 — Parametric concurrent transition-system model** (`N` unbounded threads, `H` unbounded
   heaps, `S` unbounded segments, `P` arbitrary pages per segment, `B` arbitrary block capacity per
   `(page, bin)`), covering all 6 lock-free reclamation functions plus allocation, local free,
   `SEGMENT_POOL`, `SEGMENTS` registry, `purge_segment`/`give_back`, and `abandon_heap`/`adopt`.

3. **Part 3 — Positive controls (formally proved counterexamples)**:
   - `bug_without_remote_busy`: reproduces commit `50a11eaab` (pre-`remote_busy` page UAF /
     cross-heap reassignment while a thread is mid-`free_remote`).
   - `bug_in_remote_before_remote_busy_sweep`: reproduces a real SC-reachable TOCTOU cross-heap
     page UAF in `sweep_heap` (checking `!in_remote` before `!remote_busy`), where `sweep_heap`
     frees `pg` and pools its segment to `h2` while `pg` remains on `h1.remote_pages`, causing
     `h1`'s `drain_remote_pages` to drain `h2`'s live page.
   - `bug_in_remote_before_remote_busy_local`: reproduces the same TOCTOU bug in `free_local_slow`.

4. **Part 4 & Part 5 — Inductive invariant & main safety theorems** for the fixed protocol
   (landed in commit `3e789917a`: `!remote_busy` checked before `!in_remote`, `SeqCst` empty-check
   in `collect_thread_free`, and `register_segment` after initializing `seg.heap`):
   - **Theorem 1 (`no_page_uaf`)**: No reachable state ever frees, pools, or reassigns a page while
     any thread's PC is inside `free_remote` referencing that page, nor dereferences a null heap.
   - **Theorem 2 (`block_partition_and_conservation`)**: Every block in every assigned page belongs
     to exactly one disjoint set (`live ∪ preCas`, `localFree`, `remoteFree`, `unallocated`), with
     exact `used` and capacity conservation (no double-alloc, no lost blocks).
   - **Theorem 3 (`queue_and_handoff_safety`)**: `remote_pages` has no duplicates and never holds a
     page from another heap; `in_remote` satisfies an exact 3-way exclusive token invariant
     (proving `remote_next` data-race freedom); bin queue coherence holds; `abandon_heap`, `adopt`,
     `SEGMENT_POOL`, and `SEGMENTS` preserve ownership with zero leaked segments or pages.
   - **Theorem 4 (`purge_safety`)**: `purge_page`/`purge_segment` (`give_back` / `MADV_DONTNEED`)
     never purges any assigned page or any page with live, remote, or in-flight blocks.

## Line-by-Line Rust ↔ Lean Correspondence Table

| `engines/slean-rt-core/src/alloc.rs` | Lean Model (`Step` / Def) |
|---|---|
| `L21-50` `SEG_SHIFT`, `PAGE_SHIFT`, `bin_of`, `bin_size` | `SEG_SHIFT`, `PAGE_SHIFT`, `binOf`, `binSize` |
| `L412-421` `segment_of`, `page_of` | `segmentOf`, `pageIdxOf` |
| `L510-532` `new_segment` (from `SEGMENT_POOL`) | `Step.takeSegmentFromPool` |
| `L533-559` `new_segment` (fresh `os_alloc_segment` + `register_segment`) | `Step.allocFreshSegment` |
| `L563-605` `alloc_page` | `Step.allocPage` |
| `L608-625` `free_page` | `Step.reclaimFinish` (fixed/checkInRemoteFirst), `Step.reclaimNoRemoteBusy` |
| `L684-710` `collect_thread_free` | `Step.allocSlowCollect`, `Step.drainCollect`, `Step.sweepCollect` |
| `L715-719` `remote_busy` | `Step.reclaimStart` (fixed), `Step.reclaimFinish` (checkInRemoteFirst) |
| `L723-743` `extend_free` | `Step.extendFree` |
| `L746-762` `drain_remote_pages` (`L750` swap, `L751-753` clear `in_remote`, `L754` collect, `L755-758` requeue) | `Step.drainStart`, `Step.drainPopClearRemote`, `Step.drainCollect`, `Step.drainRequeue`, `Step.drainDone` |
| `L781-799` `alloc_slow` (`L781` pop, `L784` collect, `L786` extend, `L792-793` mark full, `L794-798` Dekker recheck) | `Step.allocFast`, `Step.allocSlowCollect`, `Step.extendFree`, `Step.markFullStart`, `Step.markFullCheck` |
| `L889-907` `free_block_now` (owner vs remote branch) | `Step.freeLocal`, `Step.frStart` |
| `L910-930` `free_local_slow` (unfull + empty-page 2-check reclaim) | `Step.freeLocal`, `Step.reclaimStart`, `Step.reclaimFinish` |
| `L939` `free_remote`: `remote_busy.fetch_add(1, SeqCst)` | `Step.frIncBusy` |
| `L940-952` `free_remote`: `thread_free` CAS push (`SeqCst`) | `Step.frPushBlock` |
| `L953` (left) `free_remote`: `in_full.load(SeqCst)` | `Step.frReadFullTrue`, `Step.frReadFullFalse` |
| `L953` (right) `free_remote`: `in_remote.swap(true, SeqCst)` | `Step.frSwapRemoteWin`, `Step.frSwapRemoteLose` |
| `L954` `free_remote`: `let heap = (*seg).heap` | `Step.frReadHeap`, `Step.frReadHeapNull` |
| `L955-967` `free_remote`: `remote_pages` CAS push (`AcqRel`) | `Step.frPushRemote` |
| `L970` `free_remote`: `remote_busy.fetch_sub(1, Release)` | `Step.frDecBusy` |
| `L1033-1091` `init_heap` (fresh heap / adopt from `ABANDONED`) | `Step.createHeap`, `Step.adoptHeap` |
| `L1284-1324, L1452-1521` `purge_segment`, `give_back` | `Step.purgePage`, `Step.purgePooledSegment` |
| `L1374-1524` `sweep_heap` (drain, collect, 2-check reclaim, requeue full, pool empty segment) | `Step.drainStart`..`Step.drainDone`, `Step.sweepCollect`, `Step.reclaimStart`, `Step.reclaimFinish`, `Step.sweepRequeueFull`, `Step.poolEmptySegment` |
| `L1526-1538` `abandon_heap` | `Step.abandonHeap` |
| `L1960-1972` `RustAlloc::{from_heap, heap_size}` | `fromHeap`, `heapSize` |

## Weak-Memory / Atomic Ordering Audit (C++20 / Rust Memory Model)

Every atomic operation in the protocol is audited against the happens-before (`hb`) and `SeqCst`
total-order (`S`) edges required by the inductive proofs:

1. **`free_remote` L939 (`remote_busy.fetch_add(1, SeqCst)`) → L943 (`thread_free` CAS `SeqCst`)
   vs `collect_thread_free` L694 (`thread_free.swap(null, Acquire)`) → `remote_busy` L718 (`SeqCst`):**
   - `R_a`'s `fetch_add(1)` is sequenced-before `R_a`'s `(*b).next` write and `thread_free` CAS
     (`SeqCst`, which has `AcqRel` semantics and continues release sequences across multiple
     concurrent remote pushers `R_a`, `R_b`).
   - Owner's `thread_free.swap(null, Acquire)` synchronizes-with the head CAS (and transitively
     with every earlier CAS in the release sequence), establishing `R_i.fetch_add(1) hb O.remote_busy.load`.
   - Therefore, once owner sees `used == 0`, `O.remote_busy.load(SeqCst)` cannot read the stale `0`
     from before any collected block's `fetch_add(1)`.
   - Conversely, each `R_i`'s `remote_busy.fetch_sub(1, Release)` (L970) forms a C++20 RMW release
     sequence on `remote_busy`; when `O.remote_busy.load(SeqCst)` (Acquire) reads `0`, EVERY `R_i`'s
     reads/writes of `pg` (`in_full`, `in_remote`, `(*seg).heap`, `remote_next`, `remote_pages`)
     happen-before `O`'s subsequent `in_remote.load`, `free_page`, and `poolEmptySegment` (`(*seg).heap = null`).
   - **CRITICAL BUG FOUND (Bugs 1 & 2):** `sweep_heap` L1403 and `free_local_slow` L921→L924 checked
     `!in_remote` BEFORE `!remote_busy` — broken even under SC (see Positive Controls below).
     Checking `!remote_busy(pg)` FIRST and `!in_remote.load(SeqCst)` SECOND makes `in_remote`
     quiescent and ordered after every `R_i`'s `fetch_sub(1, Release)`.

2. **`alloc_slow` L793 (`in_full.store(true, SeqCst)`) → L794 (`thread_free.load(SeqCst)`)
   vs `free_remote` L943 (`thread_free` CAS `SeqCst`) → L953 (`in_full.load(SeqCst)`):**
   - Classic Dekker store-load pair in `S`: either L793 `<_S` L953 (remote observes `in_full == true`
     and pushes `pg` to `remote_pages`) or L943 `<_S` L794 (owner observes `thread_free != null`,
     clears `in_full`, and re-queues `pg`). Ordering is sufficient.

3. **`drain_remote_pages` L753 (`in_remote.store(false, SeqCst)`) → L754 (`collect_thread_free` L691)
   vs `free_remote` L943 (`thread_free` CAS `SeqCst`) → L953 (`in_remote.swap(true, SeqCst)`):**
   - **WEAK-MEMORY BUG FOUND (Bug 3, ARM64 / C++20):** In `collect_thread_free` L691, the early-exit
     check used `thread_free.load(Ordering::Relaxed)`. On ARM64, `in_remote.store(false, SeqCst)`
     compiles to `STLR` and `thread_free.load(Relaxed)` to plain `LDR`, which ARMv8 permits to
     reorder (`STLR` → `LDAR` is ordered, `STLR` → `LDR` is NOT); in C++20 a `Relaxed` load is
     excluded from `S`. Thus a remote thread `R2` pushing `b2` can observe `in_remote == true`
     (skipping `remote_pages` push) while owner clears `in_remote = false` and observes
     `thread_free == null` — stranding a full page off its bin queue and off `remote_pages`.
   - **Fix:** Upgrade L691 `thread_free.load` from `Relaxed` to `SeqCst` (plain `MOV` on x86-64,
     `LDAR` on ARM64).

4. **`remote_next` non-atomic link (`free_remote` L957 vs `drain_remote_pages` L752):**
   - `free_remote` L957 (`(*pg).remote_next = h`) → `remote_pages` CAS (`AcqRel`, L958) synchronizes
     with `drain_remote_pages` `remote_pages.swap(null, AcqRel)` (L750) → L752 (`let next = (*pg).remote_next`).
   - L752 is sequenced-before L753 (`in_remote.store(false, SeqCst)`, Release), which synchronizes
     with the next remote winner's L953 (`in_remote.swap(true, SeqCst)`, Acquire) → L957.
   - Combined with Theorem 3's 3-way exclusive `in_remote` token invariant, `remote_next` is 100%
     data-race free under C++20.

5. **Owner-only `in_full` Relaxed loads/stores (`alloc_page` L598, `drain_remote_pages` L755-756,
   `alloc_slow` L796, `free_local_slow` L915-916, `sweep_heap` L1404-1416):**
   - Owner is the sole writer of `in_full`; owner Relaxed loads always read owner's latest write.
   - A remote thread observing a slightly stale `in_full == true` after owner wrote `false` merely
     performs a benign push onto `remote_pages` while holding `remote_busy ≥ 1`; `drain_remote_pages`
     pops it and skips `queue_push_back` when `in_full == false`.

6. **`ABANDONED` / `SEGMENT_POOL` / `SEGMENTS` `WordLock` (`Acquire` lock / `Release` unlock):**
   - `abandon_heap` L1532-1536 (`owner = 0`, push `ABANDONED` under Release) synchronizes with
     `init_heap` L1041 (`ABANDONED` Acquire pop), establishing full happens-before across adoption.
   - `sweep_heap` L1433-1445 (`owner = 0`, `heap = null`, push `SEGMENT_POOL` under Release)
     synchronizes with `new_segment` L511 (`SEGMENT_POOL` Acquire pop).
   - **Minor finding #4:** `new_segment` L534 called `register_segment(seg)` (publishing `seg` into
     `SEGMENTS`) before writing `(*seg).owner` (L536) and `(*seg).heap = heap` (L537) outside
     `SEGMENTS.lock()`, racing with `heap_stats()` L1853. Initializing `owner`/`heap`/`free_pages`
     before `register_segment(seg)` closes this race; the model enforces `registered → initialized`.
-/

namespace AllocProtocol

/-!
## Part 1: Size-Class, Alignment, and Pointer-Bitmask Arithmetic

Exact translations of `alloc.rs:L21-50, L411-421, L538-550, L588-597, L1960-1972`.
-/

section Arithmetic

def SEG_SHIFT : Nat := 22
def SEG_SIZE : Nat := 2 ^ SEG_SHIFT        -- 4 MiB = 4,194,304
def PAGE_SHIFT : Nat := 16
def PAGE_SIZE : Nat := 2 ^ PAGE_SHIFT      -- 64 KiB = 65,536
def PAGES_PER_SEG : Nat := SEG_SIZE / PAGE_SIZE  -- 64
def MEDIUM_MAX : Nat := 32 * 1024          -- 32,768
def NBINS : Nat := 128 + 8 * 5             -- 168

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
  decide (align ≤ 16 ∧ size ≤ MEDIUM_MAX)

/-- Exact Lean specification of `RustAlloc::heap_size` (`alloc.rs:L1970-1972`).
    Note `(size + 15) & !15 = ((size + 15) / 16) * 16`. -/
def heapSize (size align : Nat) : Nat :=
  if align > 8 then ((size + 15) / 16) * 16 else size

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

/-- For any 16-byte aligned size `1 ≤ sz ≤ MEDIUM_MAX`, `binSize (binOf sz)` is a multiple of 16
    (`alloc.rs:L1965-1972`: 16-aligned blocks stay 16-aligned in their size class). -/
theorem binSize_binOf_dvd_16 {sz : Nat} (h1 : 1 ≤ sz) (h2 : sz ≤ MEDIUM_MAX) (h16 : 16 ∣ sz) :
    16 ∣ binSize (binOf sz) := by
  obtain ⟨m, rfl⟩ := h16
  have hm1 : 1 ≤ m := by omega
  unfold binOf
  split
  · next hle =>
    have hlt : (max (16 * m) 1 - 1) / 8 < 128 := by omega
    unfold binSize
    simp only [hlt, ↓reduceIte]
    have hbin : (max (16 * m) 1 - 1) / 8 + 1 = 2 * m := by omega
    rw [hbin]
    exact ⟨m, by omega⟩
  · next hgt =>
    dsimp only
    have ⟨hklo, _⟩ := floorLog2_range (n := 16 * m - 1) (by omega) (by unfold MEDIUM_MAX at h2; omega)
    generalize hk : floorLog2 (16 * m - 1) = k at hklo ⊢
    generalize hj : (16 * m - 1) / 2 ^ (k - 3) % 8 = j
    have hge : ¬ (128 + (k - 10) * 8 + j < 128) := by omega
    unfold binSize
    simp only [hge, ↓reduceIte]
    have hd : (128 + (k - 10) * 8 + j - 128) / 8 + 10 = k := by omega
    have hm' : (128 + (k - 10) * 8 + j - 128) % 8 = j := by omega
    rw [hd, hm']
    have h16_step : 16 ∣ 2 ^ (k - 3) := by
      have : k - 3 = 4 + (k - 7) := by omega
      rw [this, Nat.pow_add]
      exact ⟨2 ^ (k - 7), rfl⟩
    have h16_k : 16 ∣ 2 ^ k := by
      have : k = 4 + (k - 4) := by omega
      rw [this, Nat.pow_add]
      exact ⟨2 ^ (k - 4), rfl⟩
    exact Nat.dvd_add h16_k (Nat.dvd_trans h16_step (Nat.dvd_mul_left _ _))

/-- `RustAlloc::from_heap` + `heap_size` properties:
    1. `heapSize` covers `size` and stays `≤ MEDIUM_MAX`.
    2. When `align > 8`, `heapSize` is a multiple of 16, so `binSize (binOf (heapSize ...))` is
       a multiple of 16 (when `size ≥ 1`).
    3. `alloc`, `dealloc`, and `realloc` agree on routing because `fromHeap` depends only on
       `(size, align)`. -/
theorem rustAlloc_routing_and_alignment {size align : Nat}
    (hfh : fromHeap size align = true) :
    size ≤ heapSize size align ∧
    heapSize size align ≤ MEDIUM_MAX ∧
    (align > 8 → 16 ∣ heapSize size align) ∧
    (1 ≤ size → align > 8 → 16 ∣ binSize (binOf (heapSize size align))) := by
  unfold fromHeap MEDIUM_MAX at hfh
  simp only [decide_eq_true_eq] at hfh
  obtain ⟨halign, hsz⟩ := hfh
  unfold heapSize MEDIUM_MAX
  split
  · next hgt =>
    have hle : ((size + 15) / 16) * 16 ≤ 32768 := by omega
    have hge : size ≤ ((size + 15) / 16) * 16 := by omega
    have hdvd : 16 ∣ ((size + 15) / 16) * 16 := ⟨(size + 15) / 16, Nat.mul_comm ..⟩
    refine ⟨hge, hle, fun _ => hdvd, fun h1 _ => ?_⟩
    exact binSize_binOf_dvd_16 (by omega) hle hdvd
  · next hle =>
    exact ⟨Nat.le_refl _, hsz, fun hgt => absurd hgt hle, fun _ hgt => absurd hgt hle⟩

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
    every block is aligned to `a` whenever `a ∣ 256` and `a ∣ bsize` (covering both 8-byte and
    16-byte alignment!). -/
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

/-!
## Part 2: Pure-`Init` List Lemmas and Concurrent Transition-System Model
-/

section ListHelpers

private theorem perm_move_head_to_first {α : Type} {x : α} {a b c d : List α} :
    ((x :: a) ++ b ++ c ++ d).Perm (a ++ b ++ (x :: c) ++ d) := by
  have h1 : ((x :: a) ++ b ++ c).Perm (a ++ b ++ (x :: c)) := by
    have heq1 : (x :: a) ++ b ++ c = x :: ((a ++ b) ++ c) := by simp [List.append_assoc]
    have heq2 : a ++ b ++ (x :: c) = (a ++ b) ++ (x :: c) := rfl
    rw [heq1, heq2]
    exact List.perm_middle.symm
  exact h1.append_right d

private theorem perm_move_first_to_third {α : Type} [BEq α] [LawfulBEq α]
    {x : α} {a b c d : List α} (hx : x ∈ a) :
    (a.erase x ++ b ++ (x :: c) ++ d).Perm (a ++ b ++ c ++ d) :=
  perm_move_head_to_first.symm.trans
    ((((List.perm_cons_erase hx).symm.append_right b).append_right c).append_right d)

private theorem perm_move_first_to_second {α : Type} [BEq α] [LawfulBEq α]
    {x : α} {a b c d : List α} (hx : x ∈ a) :
    (a.erase x ++ (x :: b) ++ c ++ d).Perm (a ++ b ++ c ++ d) := by
  have h1 : (a.erase x ++ (x :: b)).Perm (a ++ b) :=
    List.perm_middle.trans ((List.perm_cons_erase hx).symm.append_right b)
  exact (h1.append_right c).append_right d

private theorem perm_move_second_to_fourth {α : Type} {x : α} {a b b' c d : List α}
    (hb : b.Perm (x :: b')) :
    (a ++ b' ++ c ++ (x :: d)).Perm (a ++ b ++ c ++ d) := by
  have h1 : (a ++ b' ++ c ++ (x :: d)).Perm (x :: (a ++ b' ++ c ++ d)) := List.perm_middle
  have h2 : (a ++ (x :: b') ++ c ++ d).Perm (x :: (a ++ b' ++ c ++ d)) := by
    have hm : (a ++ (x :: b')).Perm (x :: (a ++ b')) := List.perm_middle
    have hstep := (hm.append_right c).append_right d
    simp only [List.append_assoc, List.cons_append] at hstep ⊢
    exact hstep
  have h3 : (a ++ (x :: b') ++ c ++ d).Perm (a ++ b ++ c ++ d) :=
    (((hb.symm.append_left a).append_right c).append_right d)
  exact h1.trans (h2.symm.trans h3)

private theorem perm_collect_fourth_to_third {α : Type} {a b c d : List α} :
    (a ++ b ++ (d ++ c) ++ []).Perm (a ++ b ++ c ++ d) := by
  simp only [List.append_nil]
  have hcd : (d ++ c).Perm (c ++ d) := List.perm_append_comm
  have h := hcd.append_left (a ++ b)
  simpa [List.append_assoc] using h

private theorem mem_range'_one {s n x : Nat} :
    x ∈ List.range' s n ↔ s ≤ x ∧ x < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - s, by omega, by omega⟩

end ListHelpers

section Model

abbrev ThreadId := Nat
abbrev HeapId   := Nat
abbrev SegId    := Nat
abbrev PageId   := Nat
abbrev BinId    := Nat
abbrev BlockIdx := Nat

/-- Parametric allocator geometry (Invariant I1): arbitrary segment count, arbitrary pages per
    segment, arbitrary bins, and arbitrary positive block capacity per `(page, bin)`. -/
structure Config where
  segOf : PageId → SegId
  segPages : SegId → List PageId
  binCap : PageId → BinId → Nat
  segPages_nodup : ∀ s, (segPages s).Nodup
  mem_segPages_iff : ∀ s p, p ∈ segPages s ↔ segOf p = s
  binCap_pos : ∀ p bin, 0 < binCap p bin

/-- Protocol variant, parameterized so the exact same state machine proves both counterexamples
    and the inductive safety theorems:
    - `noRemoteBusy`: pre-`50a11eaab` (no `remote_busy` guard).
    - `checkInRemoteFirst`: commit `50a11eaab` (`sweep_heap:L1403` and `free_local_slow:L921→924`
      check `!in_remote` before `!remote_busy`).
    - `fixed`: checks `!remote_busy` before `!in_remote` (hotfix). -/
inductive ProtocolMode where
  | noRemoteBusy
  | checkInRemoteFirst
  | fixed
  deriving DecidableEq, Repr

/-- Per-thread program counter: every atomic operation in `free_remote`, `drain_remote_pages`,
    `alloc_slow` (mark full), `sweep_heap`, and `free_local_slow` is an explicit step. -/
inductive PC where
  | idle
  -- `free_remote(seg, pg, b)` (alloc.rs:L933-972); `origH` is ghost metadata recording `seg.heap` at entry
  | frStart (p : PageId) (b : BlockIdx) (origH : HeapId)
  | frPushThreadFree (p : PageId) (b : BlockIdx) (origH : HeapId)
  | frCheckFull (p : PageId) (origH : HeapId)
  | frSwapRemote (p : PageId) (origH : HeapId)
  | frReadHeap (p : PageId) (origH : HeapId)
  | frPushRemotePage (p : PageId) (h : HeapId) (origH : HeapId)
  | frDecBusy (p : PageId) (origH : HeapId)
  | frNullHeapFault (p : PageId) (origH : HeapId)
  -- `drain_remote_pages(heap)` (alloc.rs:L746-762)
  | drainLoop (h : HeapId) (todo : List PageId)
  | drainCollect (h : HeapId) (p : PageId) (rest : List PageId)
  | drainRequeue (h : HeapId) (p : PageId) (rest : List PageId)
  -- `alloc_slow` mark-full + Dekker recheck (alloc.rs:L792-798)
  | markFullCheck (h : HeapId) (p : PageId)
  -- Two-step empty-page reclamation (`sweep_heap:L1403-1410`, `free_local_slow:L919-928`)
  | reclaimCheck2 (h : HeapId) (p : PageId) (fromLocal : Bool)
  deriving DecidableEq, Repr

/-- Concrete + ghost state of one page (`struct Page`, alloc.rs:L58-90). -/
structure PageState where
  assigned : Bool
  purged : Bool
  bin : BinId
  cap : Nat
  bump : Nat
  free : List BlockIdx
  threadFree : List BlockIdx
  used : Nat
  inFull : Bool
  inRemote : Bool
  remoteBusy : Nat
  inBinQueue : Bool
  -- Ghost fields (never read by transitions except to constrain caller contract I5)
  live : List BlockIdx
  preCas : List (ThreadId × BlockIdx)
  busyThreads : List ThreadId
  deriving DecidableEq, Repr

def PageState.init : PageState :=
  { assigned := false, purged := true, bin := 0, cap := 0, bump := 0
    free := [], threadFree := [], used := 0
    inFull := false, inRemote := false, remoteBusy := 0, inBinQueue := false
    live := [], preCas := [], busyThreads := [] }

/-- All blocks carved out of `[0, bump)` across the 4 active lists. -/
def PageState.carved (pg : PageState) : List BlockIdx :=
  pg.live ++ pg.preCas.map Prod.snd ++ pg.free ++ pg.threadFree

/-- State of one segment (`struct Segment`, alloc.rs:L93-108). -/
structure SegState where
  mapped : Bool
  registered : Bool
  owner : ThreadId
  heap : Option HeapId
  deriving DecidableEq, Repr

def SegState.init : SegState :=
  { mapped := false, registered := false, owner := 0, heap := none }

/-- State of one heap (`struct Heap`, alloc.rs:L113-132). -/
structure HeapState where
  allocated : Bool
  tid : ThreadId
  remotePages : List PageId
  segments : List SegId
  deriving DecidableEq, Repr

def HeapState.init : HeapState :=
  { allocated := false, tid := 0, remotePages := [], segments := [] }

/-- Global state of the allocator across all threads, heaps, segments, and pages. -/
structure State where
  pages : PageId → PageState
  segs : SegId → SegState
  heaps : HeapId → HeapState
  threadHeap : ThreadId → Option HeapId
  pc : ThreadId → PC
  abandonedHeaps : List HeapId
  segmentPool : List SegId
  registry : List SegId

def State.init : State :=
  { pages := fun _ => PageState.init
    segs := fun _ => SegState.init
    heaps := fun _ => HeapState.init
    threadHeap := fun _ => none
    pc := fun _ => .idle
    abandonedHeaps := []
    segmentPool := []
    registry := [] }

/-! ### Functional update helpers -/

def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (k x : α) (v : β)
    (h : x ≠ k) : upd f k v x = f x := by simp [upd, h]

/-- Helper performing `free_page(heap, pg)` (`alloc.rs:L608-625`, `L1404-1410`):
    clears owner fields, leaving atomic fields (`inRemote`, `remoteBusy`, `threadFree`) untouched
    exactly as `alloc.rs` does! -/
def doFreePage (pg : PageState) : PageState :=
  { pg with
    assigned := false
    purged := false
    cap := 0
    bump := 0
    free := []
    used := 0
    inFull := false
    inBinQueue := false }

/-- Helper performing `collect_thread_free(pg)` (`alloc.rs:L684-710`). -/
def doCollect (pg : PageState) : PageState :=
  if pg.threadFree.isEmpty then pg
  else
    { pg with
      free := pg.threadFree ++ pg.free
      threadFree := []
      used := pg.used - pg.threadFree.length }

/-! ### Named state-update functions (linear DAG size, zero AST blowup) -/

def stCreateHeap (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with allocated := true, tid := t }
    threadHeap := upd s.threadHeap t (some h) }

def stAbandonHeap (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with tid := 0 }
    segs := fun seg =>
      if (s.segs seg).heap = some h then { (s.segs seg) with owner := 0 } else s.segs seg
    threadHeap := upd s.threadHeap t none
    abandonedHeaps := h :: s.abandonedHeaps }

def stAdoptHeap (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with tid := t }
    segs := fun seg =>
      if (s.segs seg).heap = some h then { (s.segs seg) with owner := t } else s.segs seg
    threadHeap := upd s.threadHeap t (some h)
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
        assigned := true, purged := false, bin := bin, cap := cfg.binCap p bin
        bump := 0, free := [], used := 0, inFull := false, inBinQueue := true } }

def stExtendFree (p : PageId) (k : Nat) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := List.range' (s.pages p).bump k
        bump := (s.pages p).bump + k } }

def stAllocFast (p : PageId) (b : BlockIdx) (bs : List BlockIdx) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := bs, used := (s.pages p).used + 1, live := b :: (s.pages p).live } }

def stCollect (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p (doCollect (s.pages p)) }

def stMarkFullStart (t : ThreadId) (h : HeapId) (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p { (s.pages p) with inBinQueue := false, inFull := true }
    pc := upd s.pc t (.markFullCheck h p) }

def stMarkFullCheckEmpty (t : ThreadId) (s : State) : State :=
  { s with pc := upd s.pc t .idle }

def stMarkFullCheckRace (t : ThreadId) (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p { (s.pages p) with inFull := false, inBinQueue := true }
    pc := upd s.pc t .idle }

def stFreeLocal (p : PageId) (b : BlockIdx) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        free := b :: (s.pages p).free, used := (s.pages p).used - 1
        live := (s.pages p).live.erase b, inFull := false, inBinQueue := true } }

def stDrainStart (t : ThreadId) (h : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with remotePages := [] }
    pc := upd s.pc t (.drainLoop h (s.heaps h).remotePages) }

def stDrainPopClearRemote (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p { (s.pages p) with inRemote := false }
    pc := upd s.pc t (.drainCollect h p rest) }

def stDrainCollect (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p (doCollect (s.pages p))
    pc := upd s.pc t (.drainRequeue h p rest) }

def stDrainRequeuePush (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p { (s.pages p) with inFull := false, inBinQueue := true }
    pc := upd s.pc t (.drainLoop h rest) }

def stDrainRequeueSkip (t : ThreadId) (h : HeapId) (rest : List PageId) (s : State) : State :=
  { s with pc := upd s.pc t (.drainLoop h rest) }

def stDrainDone (t : ThreadId) (s : State) : State :=
  { s with pc := upd s.pc t .idle }

def stSweepRequeueFull (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p { (s.pages p) with inFull := false, inBinQueue := true } }

def stFreePageOnly (p : PageId) (s : State) : State :=
  { s with pages := upd s.pages p (doFreePage (s.pages p)) }

def stReclaimStart (t : ThreadId) (h : HeapId) (p : PageId) (fromLocal : Bool) (s : State) : State :=
  { s with pc := upd s.pc t (.reclaimCheck2 h p fromLocal) }

def stReclaimFinishFree (t : ThreadId) (p : PageId) (fromLocal : Bool) (s : State) : State :=
  let pg := if fromLocal then doCollect (s.pages p) else s.pages p
  { s with pages := upd s.pages p (doFreePage pg), pc := upd s.pc t .idle }

def stReclaimFinishAbort (t : ThreadId) (p : PageId) (fromLocal : Bool) (s : State) : State :=
  let pg := if fromLocal then doCollect (s.pages p) else s.pages p
  { s with pages := upd s.pages p pg, pc := upd s.pc t .idle }

def stFrStart (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        live := (s.pages p).live.erase b
        preCas := (t, b) :: (s.pages p).preCas }
    pc := upd s.pc t (.frStart p b origH) }

def stFrIncBusy (mode : ProtocolMode) (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      (if mode = .noRemoteBusy then s.pages p
       else { (s.pages p) with
              remoteBusy := (s.pages p).remoteBusy + 1
              busyThreads := t :: (s.pages p).busyThreads })
    pc := upd s.pc t (.frPushThreadFree p b origH) }

def stFrPushBlock (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      { (s.pages p) with
        threadFree := b :: (s.pages p).threadFree
        preCas := (s.pages p).preCas.erase (t, b) }
    pc := upd s.pc t (.frCheckFull p origH) }

def stFrReadFullTrue (t : ThreadId) (p : PageId) (origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frSwapRemote p origH) }

def stFrReadFullFalse (t : ThreadId) (p : PageId) (origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frDecBusy p origH) }

def stFrSwapRemoteWin (t : ThreadId) (p : PageId) (origH : HeapId) (s : State) : State :=
  { s with
    pages := upd s.pages p { (s.pages p) with inRemote := true }
    pc := upd s.pc t (.frReadHeap p origH) }

def stFrSwapRemoteLose (t : ThreadId) (p : PageId) (origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frDecBusy p origH) }

def stFrReadHeap (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frPushRemotePage p h origH) }

def stFrReadHeapNull (t : ThreadId) (p : PageId) (origH : HeapId) (s : State) : State :=
  { s with pc := upd s.pc t (.frNullHeapFault p origH) }

def stFrPushRemote (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State) : State :=
  { s with
    heaps := upd s.heaps h { (s.heaps h) with remotePages := p :: (s.heaps h).remotePages }
    pc := upd s.pc t (.frDecBusy p origH) }

def stFrDecBusy (mode : ProtocolMode) (t : ThreadId) (p : PageId) (s : State) : State :=
  { s with
    pages := upd s.pages p
      (if mode = .noRemoteBusy then s.pages p
       else { (s.pages p) with
              remoteBusy := (s.pages p).remoteBusy - 1
              busyThreads := (s.pages p).busyThreads.erase t })
    pc := upd s.pc t .idle }

/-! ### Transition relation `Step cfg mode s s'` -/

inductive Step (cfg : Config) (mode : ProtocolMode) : State → State → Prop where
  -- 1. Heap lifecycle (`init_heap` L1033-1091, `abandon_heap` L1526-1538)
  | createHeap (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hnone : s.threadHeap t = none)
      (hunalloc : (s.heaps h).allocated = false) :
      Step cfg mode s (stCreateHeap t h s)

  | abandonHeap (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h) :
      Step cfg mode s (stAbandonHeap t h s)

  | adoptHeap (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hnone : s.threadHeap t = none)
      (hab : h ∈ s.abandonedHeaps) :
      Step cfg mode s (stAdoptHeap t h s)

  -- 2. Segment lifecycle (`new_segment` L504-560, `sweep_heap` L1431-1448, `purge_segment` L1284-1324)
  | allocFreshSegment (t : ThreadId) (h : HeapId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hunmapped : (s.segs seg).mapped = false) :
      Step cfg mode s (stAllocFreshSegment t h seg s)

  | takeSegmentFromPool (t : ThreadId) (h : HeapId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hpool : seg ∈ s.segmentPool) :
      Step cfg mode s (stTakeSegmentFromPool t h seg s)

  | poolEmptySegment (t : ThreadId) (h : HeapId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : seg ∈ (s.heaps h).segments)
      (hempty : ∀ p ∈ cfg.segPages seg, (s.pages p).assigned = false) :
      Step cfg mode s (stPoolEmptySegment h seg s)

  | purgePage (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hunassigned : (s.pages p).assigned = false) :
      Step cfg mode s (stPurgePage p s)

  | purgePooledSegment (t : ThreadId) (seg : SegId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hpool : seg ∈ s.segmentPool) :
      Step cfg mode s (stPurgePooledSegment cfg seg s)

  -- 3. Page allocation & block carving (`alloc_page` L563-605, `extend_free` L723-743, `alloc_block` L828-843)
  | allocPage (t : ThreadId) (h : HeapId) (p : PageId) (bin : BinId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hunassigned : (s.pages p).assigned = false) :
      Step cfg mode s (stAllocPage cfg p bin s)

  | extendFree (t : ThreadId) (h : HeapId) (p : PageId) (k : Nat) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hq : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = [])
      (hkpos : 1 ≤ k) (hkle : (s.pages p).bump + k ≤ (s.pages p).cap) :
      Step cfg mode s (stExtendFree p k s)

  | allocFast (t : ThreadId) (h : HeapId) (p : PageId) (b : BlockIdx) (bs : List BlockIdx) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hq : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = b :: bs) :
      Step cfg mode s (stAllocFast p b bs s)

  | allocSlowCollect (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true) :
      Step cfg mode s (stCollect p s)

  -- `alloc_slow` L792-798: mark page full, then Dekker recheck of `thread_free`
  | markFullStart (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hq : (s.pages p).inBinQueue = true)
      (hfree : (s.pages p).free = [])
      (hbump : (s.pages p).bump = (s.pages p).cap) :
      Step cfg mode s (stMarkFullStart t h p s)

  | markFullCheckEmpty (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (hpc : s.pc t = .markFullCheck h p)
      (hempty : (s.pages p).threadFree.isEmpty = true) :
      Step cfg mode s (stMarkFullCheckEmpty t s)

  | markFullCheckRace (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (hpc : s.pc t = .markFullCheck h p)
      (hnonempty : (s.pages p).threadFree.isEmpty = false) :
      Step cfg mode s (stMarkFullCheckRace t p s)

  -- 4. Local free (`free_block_now` L896-902 + `free_local_slow` L910-918 unfull)
  | freeLocal (t : ThreadId) (h : HeapId) (p : PageId) (b : BlockIdx) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hsegOwn : (s.segs (cfg.segOf p)).owner = t)
      (hass : (s.pages p).assigned = true)
      (hlive : b ∈ (s.pages p).live) :
      Step cfg mode s (stFreeLocal p b s)

  -- 5. `drain_remote_pages` (alloc.rs:L746-762)
  | drainStart (t : ThreadId) (h : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h) :
      Step cfg mode s (stDrainStart t h s)

  | drainPopClearRemote (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State)
      (hpc : s.pc t = .drainLoop h (p :: rest)) :
      Step cfg mode s (stDrainPopClearRemote t h p rest s)

  | drainCollect (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State)
      (hpc : s.pc t = .drainCollect h p rest) :
      Step cfg mode s (stDrainCollect t h p rest s)

  | drainRequeuePush (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State)
      (hpc : s.pc t = .drainRequeue h p rest)
      (hfull : (s.pages p).inFull = true)
      (hfree : !(s.pages p).free.isEmpty = true) :
      Step cfg mode s (stDrainRequeuePush t h p rest s)

  | drainRequeueSkip (t : ThreadId) (h : HeapId) (p : PageId) (rest : List PageId) (s : State)
      (hpc : s.pc t = .drainRequeue h p rest)
      (hcond : ((s.pages p).inFull && !(s.pages p).free.isEmpty) = false) :
      Step cfg mode s (stDrainRequeueSkip t h rest s)

  | drainDone (t : ThreadId) (h : HeapId) (s : State)
      (hpc : s.pc t = .drainLoop h []) :
      Step cfg mode s (stDrainDone t s)

  -- 6. `sweep_heap` requeue full (L1411-1418) & empty-page reclamation (`sweep_heap:L1403-1410`, `free_local_slow:L919-928`)
  | sweepRequeueFull (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hfull : (s.pages p).inFull = true)
      (hfree : !(s.pages p).free.isEmpty = true)
      (hnrem : (s.pages p).inRemote = false) :
      Step cfg mode s (stSweepRequeueFull p s)

  -- Pre-50a11eaab (`noRemoteBusy`): checks only `used == 0 ∧ ¬in_remote` and calls `free_page` immediately
  | reclaimNoRemoteBusy (t : ThreadId) (h : HeapId) (p : PageId) (s : State)
      (hmode : mode = .noRemoteBusy)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hused : (s.pages p).used = 0)
      (hnrem : (s.pages p).inRemote = false) :
      Step cfg mode s (stFreePageOnly p s)

  -- Check 1 of 2-step reclamation
  | reclaimStart (t : ThreadId) (h : HeapId) (p : PageId) (fromLocal : Bool) (s : State)
      (hmode : mode ≠ .noRemoteBusy)
      (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
      (hseg : (s.segs (cfg.segOf p)).heap = some h)
      (hass : (s.pages p).assigned = true)
      (hused : (s.pages p).used = 0)
      (hchk1 : if mode = .checkInRemoteFirst then (s.pages p).inRemote = false
               else (s.pages p).remoteBusy = 0) :
      Step cfg mode s (stReclaimStart t h p fromLocal s)

  -- Check 2 of 2-step reclamation: succeeds → `free_page`
  | reclaimFinishFree (t : ThreadId) (h : HeapId) (p : PageId) (fromLocal : Bool) (s : State)
      (hpc : s.pc t = .reclaimCheck2 h p fromLocal)
      (hchk2 :
        let pg := if fromLocal then doCollect (s.pages p) else s.pages p
        (if mode = .checkInRemoteFirst then pg.used == 0 && pg.remoteBusy == 0
         else pg.used == 0 && !pg.inRemote) = true) :
      Step cfg mode s (stReclaimFinishFree t p fromLocal s)

  -- Check 2 of 2-step reclamation: fails → abort without freeing
  | reclaimFinishAbort (t : ThreadId) (h : HeapId) (p : PageId) (fromLocal : Bool) (s : State)
      (hpc : s.pc t = .reclaimCheck2 h p fromLocal)
      (hchk2 :
        let pg := if fromLocal then doCollect (s.pages p) else s.pages p
        (if mode = .checkInRemoteFirst then pg.used == 0 && pg.remoteBusy == 0
         else pg.used == 0 && !pg.inRemote) = false) :
      Step cfg mode s (stReclaimFinishAbort t p fromLocal s)

  -- 7. `free_remote(seg, pg, b)` — EVERY atomic instruction is an explicit step (alloc.rs:L933-972)
  | frStart (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State)
      (ht : t ≠ 0) (hidle : s.pc t = .idle)
      (hseg : (s.segs (cfg.segOf p)).heap = some origH)
      (hnotOwn : (s.segs (cfg.segOf p)).owner ≠ t)
      (hass : (s.pages p).assigned = true)
      (hlive : b ∈ (s.pages p).live) :
      Step cfg mode s (stFrStart t p b origH s)

  | frIncBusy (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frStart p b origH) :
      Step cfg mode s (stFrIncBusy mode t p b origH s)

  | frPushBlock (t : ThreadId) (p : PageId) (b : BlockIdx) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frPushThreadFree p b origH) :
      Step cfg mode s (stFrPushBlock t p b origH s)

  | frReadFullTrue (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frCheckFull p origH)
      (hfull : (s.pages p).inFull = true) :
      Step cfg mode s (stFrReadFullTrue t p origH s)

  | frReadFullFalse (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frCheckFull p origH)
      (hfull : (s.pages p).inFull = false) :
      Step cfg mode s (stFrReadFullFalse t p origH s)

  | frSwapRemoteWin (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frSwapRemote p origH)
      (hnrem : (s.pages p).inRemote = false) :
      Step cfg mode s (stFrSwapRemoteWin t p origH s)

  | frSwapRemoteLose (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frSwapRemote p origH)
      (hrem : (s.pages p).inRemote = true) :
      Step cfg mode s (stFrSwapRemoteLose t p origH s)

  | frReadHeap (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State)
      (hpc : s.pc t = .frReadHeap p origH)
      (hseg : (s.segs (cfg.segOf p)).heap = some h) :
      Step cfg mode s (stFrReadHeap t p h origH s)

  | frReadHeapNull (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frReadHeap p origH)
      (hseg : (s.segs (cfg.segOf p)).heap = none) :
      Step cfg mode s (stFrReadHeapNull t p origH s)

  | frPushRemote (t : ThreadId) (p : PageId) (h origH : HeapId) (s : State)
      (hpc : s.pc t = .frPushRemotePage p h origH) :
      Step cfg mode s (stFrPushRemote t p h origH s)

  | frDecBusy (t : ThreadId) (p : PageId) (origH : HeapId) (s : State)
      (hpc : s.pc t = .frDecBusy p origH) :
      Step cfg mode s (stFrDecBusy mode t p s)

/-- Reflexive-transitive closure of `Step`: states reachable from `State.init`. -/
inductive Reachable (cfg : Config) (mode : ProtocolMode) : State → Prop where
  | init : Reachable cfg mode State.init
  | step {s s' : State} : Reachable cfg mode s → Step cfg mode s s' → Reachable cfg mode s'

/-! ### PC classification predicates -/

def pcPreCas (pc : PC) (p : PageId) (b : BlockIdx) : Prop :=
  match pc with
  | .frStart p' b' _ | .frPushThreadFree p' b' _ => p' = p ∧ b' = b
  | _ => False

def pcInRemoteBusy (pc : PC) (p : PageId) : Prop :=
  match pc with
  | .frPushThreadFree p' _ _
  | .frCheckFull p' _
  | .frSwapRemote p' _
  | .frReadHeap p' _
  | .frPushRemotePage p' _ _
  | .frDecBusy p' _ => p' = p
  | _ => False

def pcInFreeRemote (pc : PC) (p : PageId) : Prop :=
  match pc with
  | .frStart p' _ _
  | .frPushThreadFree p' _ _
  | .frCheckFull p' _
  | .frSwapRemote p' _
  | .frReadHeap p' _
  | .frPushRemotePage p' _ _
  | .frDecBusy p' _
  | .frNullHeapFault p' _ => p' = p
  | _ => False

def pcFreeRemoteOrigHeap (pc : PC) (p : PageId) (h : HeapId) : Prop :=
  match pc with
  | .frStart p' _ h'
  | .frPushThreadFree p' _ h'
  | .frCheckFull p' h'
  | .frSwapRemote p' h'
  | .frReadHeap p' h'
  | .frPushRemotePage p' _ h'
  | .frDecBusy p' h'
  | .frNullHeapFault p' h' => p' = p ∧ h' = h
  | _ => False

def pcHoldsRemoteToken (pc : PC) (p : PageId) : Prop :=
  match pc with
  | .frReadHeap p' _ | .frPushRemotePage p' _ _ => p' = p
  | _ => False

def pcDrainTodo (pc : PC) (h : HeapId) : List PageId :=
  match pc with
  | .drainLoop h' todo => if h' = h then todo else []
  | .drainCollect h' _ rest => if h' = h then rest else []
  | .drainRequeue h' _ rest => if h' = h then rest else []
  | _ => []

end Model

/-!
## Part 3: Positive Controls — Formally Proved Counterexamples

These counterexample theorems prove the model has real teeth and reproduces both:
1. Commit `50a11eaab` (page freed, segment pooled, and page reassigned to another heap while a
   thread is mid-`free_remote` when `remote_busy` is omitted).
2. The `in_remote`-before-`remote_busy` TOCTOU bugs in both `sweep_heap` (L1403) and
   `free_local_slow` (L921→L924), where `free_page` frees a page while it sits on `h1.remote_pages`,
   enabling `h1`'s `drain_remote_pages` to hijack `h2`'s live page after segment reuse.
-/

section PositiveControls

/-- Minimal concrete configuration (1 page per segment, bin 0 has cap 1, bin ≥ 1 has cap 2). -/
def tinyCfg : Config where
  segOf := fun p => p
  segPages := fun s => [s]
  binCap := fun _ b => if b = 0 then 1 else 2
  segPages_nodup := fun _ => by simp
  mem_segPages_iff := fun _ _ => by simp
  binCap_pos := fun _ b => by split <;> omega

/-- Positive Control 1a (reproduces commit `50a11eaab` in `.noRemoteBusy`):
    A reachable trace frees page `0`, pools its segment, and reassigns page `0` to heap `2`
    while thread `2` is mid-`free_remote` (at `PC.frCheckFull 0 1`) referencing page `0` for heap `1`. -/
theorem bug_without_remote_busy :
    ∃ s, Reachable tinyCfg .noRemoteBusy s ∧
      ∃ t p h1 h2,
        pcFreeRemoteOrigHeap (s.pc t) p h1 ∧
        (s.pages p).assigned = true ∧
        (s.segs (tinyCfg.segOf p)).heap = some h2 ∧
        h1 ≠ h2 := by
  let r0 : Reachable tinyCfg .noRemoteBusy State.init := .init
  let r1 := r0.step (.createHeap 1 1 _ (by decide) rfl rfl rfl)
  let r2 := r1.step (.allocFreshSegment 1 1 0 _ (by decide) rfl rfl rfl)
  let r3 := r2.step (.allocPage 1 1 0 0 _ (by decide) rfl rfl rfl rfl)
  let r4 := r3.step (.extendFree 1 1 0 1 _ (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide))
  let r5 := r4.step (.allocFast 1 1 0 0 [] _ (by decide) rfl rfl rfl rfl rfl rfl)
  let r6 := r5.step (.markFullStart 1 1 0 _ (by decide) rfl rfl rfl rfl rfl rfl rfl)
  let r7 := r6.step (.markFullCheckEmpty 1 1 0 _ rfl rfl)
  let r8 := r7.step (.frStart 2 0 0 1 _ (by decide) rfl rfl (by decide) rfl (by decide))
  let r9 := r8.step (.frIncBusy 2 0 0 1 _ rfl)
  let r10 := r9.step (.frPushBlock 2 0 0 1 _ rfl)
  let r11 := r10.step (.allocSlowCollect 1 1 0 _ (by decide) rfl rfl rfl rfl)
  let r12 := r11.step (.reclaimNoRemoteBusy 1 1 0 _ rfl (by decide) rfl rfl rfl rfl rfl rfl)
  let r13 := r12.step (.poolEmptySegment 1 1 0 _ (by decide) rfl rfl (by decide)
    (by intro p hp; simp [tinyCfg] at hp; subst hp; rfl))
  let r14 := r13.step (.createHeap 3 2 _ (by decide) rfl rfl rfl)
  let r15 := r14.step (.takeSegmentFromPool 3 2 0 _ (by decide) rfl rfl (by decide))
  let r16 := r15.step (.allocPage 3 2 0 0 _ (by decide) rfl rfl rfl rfl)
  exact ⟨_, r16, 2, 0, 1, 2, ⟨rfl, rfl⟩, rfl, rfl, by decide⟩

/-- Positive Control 1b (also in `.noRemoteBusy`):
    A reachable trace reaches a state where page `0` is UNASSIGNED (`assigned = false`) while
    thread `2` is mid-`free_remote` referencing page `0` (direct page UAF). -/
theorem bug_without_remote_busy_uaf :
    ∃ s, Reachable tinyCfg .noRemoteBusy s ∧
      ∃ t p, pcInFreeRemote (s.pc t) p ∧ (s.pages p).assigned = false := by
  let r0 : Reachable tinyCfg .noRemoteBusy State.init := .init
  let r1 := r0.step (.createHeap 1 1 _ (by decide) rfl rfl rfl)
  let r2 := r1.step (.allocFreshSegment 1 1 0 _ (by decide) rfl rfl rfl)
  let r3 := r2.step (.allocPage 1 1 0 0 _ (by decide) rfl rfl rfl rfl)
  let r4 := r3.step (.extendFree 1 1 0 1 _ (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide))
  let r5 := r4.step (.allocFast 1 1 0 0 [] _ (by decide) rfl rfl rfl rfl rfl rfl)
  let r6 := r5.step (.markFullStart 1 1 0 _ (by decide) rfl rfl rfl rfl rfl rfl rfl)
  let r7 := r6.step (.markFullCheckEmpty 1 1 0 _ rfl rfl)
  let r8 := r7.step (.frStart 2 0 0 1 _ (by decide) rfl rfl (by decide) rfl (by decide))
  let r9 := r8.step (.frIncBusy 2 0 0 1 _ rfl)
  let r10 := r9.step (.frPushBlock 2 0 0 1 _ rfl)
  let r11 := r10.step (.allocSlowCollect 1 1 0 _ (by decide) rfl rfl rfl rfl)
  let r12 := r11.step (.reclaimNoRemoteBusy 1 1 0 _ rfl (by decide) rfl rfl rfl rfl rfl rfl)
  exact ⟨_, r12, 2, 0, rfl, rfl⟩

/-- Positive Control 2 (reproduces Bug 1 in `sweep_heap:L1403`, `.checkInRemoteFirst`):
    Checking `!in_remote` before `!remote_busy` allows `sweep_heap` to free page `0` and pool
    segment `0` to heap `2` while page `0` remains on `heap 1`'s `remote_pages` stack;
    thread `1`'s `drain_remote_pages` then pops and drains heap `2`'s live page `0`! -/
theorem bug_in_remote_before_remote_busy_sweep :
    ∃ s, Reachable tinyCfg .checkInRemoteFirst s ∧
      ∃ t h1 h2 p rest,
        s.pc t = .drainLoop h1 (p :: rest) ∧
        (s.pages p).assigned = true ∧
        (s.segs (tinyCfg.segOf p)).heap = some h2 ∧
        h1 ≠ h2 := by
  let r0 : Reachable tinyCfg .checkInRemoteFirst State.init := .init
  let r1 := r0.step (.createHeap 1 1 _ (by decide) rfl rfl rfl)
  let r2 := r1.step (.allocFreshSegment 1 1 0 _ (by decide) rfl rfl rfl)
  let r3 := r2.step (.allocPage 1 1 0 0 _ (by decide) rfl rfl rfl rfl)
  let r4 := r3.step (.extendFree 1 1 0 1 _ (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide))
  let r5 := r4.step (.allocFast 1 1 0 0 [] _ (by decide) rfl rfl rfl rfl rfl rfl)
  let r6 := r5.step (.markFullStart 1 1 0 _ (by decide) rfl rfl rfl rfl rfl rfl rfl)
  let r7 := r6.step (.markFullCheckEmpty 1 1 0 _ rfl rfl)
  let r8 := r7.step (.frStart 2 0 0 1 _ (by decide) rfl rfl (by decide) rfl (by decide))
  let r9 := r8.step (.frIncBusy 2 0 0 1 _ rfl)
  let r10 := r9.step (.frPushBlock 2 0 0 1 _ rfl)
  let r11 := r10.step (.frReadFullTrue 2 0 1 _ rfl rfl)
  let r12 := r11.step (.allocSlowCollect 1 1 0 _ (by decide) rfl rfl rfl rfl)
  let r13 := r12.step (.reclaimStart 1 1 0 false _ (by decide) (by decide) rfl rfl rfl rfl rfl rfl)
  let r14 := r13.step (.frSwapRemoteWin 2 0 1 _ rfl rfl)
  let r15 := r14.step (.frReadHeap 2 0 1 1 _ rfl rfl)
  let r16 := r15.step (.frPushRemote 2 0 1 1 _ rfl)
  let r17 := r16.step (.frDecBusy 2 0 1 _ rfl)
  let r18 := r17.step (.reclaimFinishFree 1 1 0 false _ rfl rfl)
  let r19 := r18.step (.poolEmptySegment 1 1 0 _ (by decide) rfl rfl (by decide)
    (by intro p hp; simp [tinyCfg] at hp; subst hp; rfl))
  let r20 := r19.step (.createHeap 3 2 _ (by decide) rfl rfl rfl)
  let r21 := r20.step (.takeSegmentFromPool 3 2 0 _ (by decide) rfl rfl (by decide))
  let r22 := r21.step (.allocPage 3 2 0 0 _ (by decide) rfl rfl rfl rfl)
  let r23 := r22.step (.drainStart 1 1 _ (by decide) rfl rfl)
  exact ⟨_, r23, 1, 1, 2, 0, [], rfl, rfl, rfl, by decide⟩

/-- Positive Control 3 (reproduces Bug 2 in `free_local_slow:L921→L924`, `.checkInRemoteFirst`):
    Checking `!in_remote` at L921 before `!remote_busy` at L924 allows `free_local_slow` to free
    page `0` while it remains on `heap 1`'s `remote_pages` stack with `in_remote = true`! -/
theorem bug_in_remote_before_remote_busy_local :
    ∃ s, Reachable tinyCfg .checkInRemoteFirst s ∧
      ∃ h1 p,
        (s.pages p).assigned = false ∧
        (s.pages p).inRemote = true ∧
        p ∈ (s.heaps h1).remotePages := by
  let r0 : Reachable tinyCfg .checkInRemoteFirst State.init := .init
  let r1 := r0.step (.createHeap 1 1 _ (by decide) rfl rfl rfl)
  let r2 := r1.step (.allocFreshSegment 1 1 0 _ (by decide) rfl rfl rfl)
  let r3 := r2.step (.allocPage 1 1 0 1 _ (by decide) rfl rfl rfl rfl)
  let r4 := r3.step (.extendFree 1 1 0 2 _ (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide))
  let r5 := r4.step (.allocFast 1 1 0 0 [1] _ (by decide) rfl rfl rfl rfl rfl rfl)
  let r6 := r5.step (.allocFast 1 1 0 1 [] _ (by decide) rfl rfl rfl rfl rfl rfl)
  let r7 := r6.step (.markFullStart 1 1 0 _ (by decide) rfl rfl rfl rfl rfl rfl rfl)
  let r8 := r7.step (.markFullCheckEmpty 1 1 0 _ rfl rfl)
  let r9 := r8.step (.frStart 2 0 0 1 _ (by decide) rfl rfl (by decide) rfl (by decide))
  let r10 := r9.step (.frIncBusy 2 0 0 1 _ rfl)
  let r11 := r10.step (.frPushBlock 2 0 0 1 _ rfl)
  let r12 := r11.step (.frReadFullTrue 2 0 1 _ rfl rfl)
  let r13 := r12.step (.allocSlowCollect 1 1 0 _ (by decide) rfl rfl rfl rfl)
  let r14 := r13.step (.sweepRequeueFull 1 1 0 _ (by decide) rfl rfl rfl rfl rfl rfl rfl)
  let r15 := r14.step (.freeLocal 1 1 0 1 _ (by decide) rfl rfl rfl rfl rfl (by decide))
  let r16 := r15.step (.reclaimStart 1 1 0 true _ (by decide) (by decide) rfl rfl rfl rfl rfl rfl)
  let r17 := r16.step (.frSwapRemoteWin 2 0 1 _ rfl rfl)
  let r18 := r17.step (.frReadHeap 2 0 1 1 _ rfl rfl)
  let r19 := r18.step (.frPushRemote 2 0 1 1 _ rfl)
  let r20 := r19.step (.frDecBusy 2 0 1 _ rfl)
  let r21 := r20.step (.reclaimFinishFree 1 1 0 true _ rfl rfl)
  exact ⟨_, r21, 1, 0, rfl, rfl, by decide⟩

end PositiveControls

/-!
## Part 4: Inductive Invariant & Preservation Proofs for `ProtocolMode.fixed`
-/

section InductiveInvariant

structure HeapInv (s : State) : Prop where
  threadHeap_props : ∀ t h, s.threadHeap t = some h →
    t ≠ 0 ∧ (s.heaps h).allocated = true ∧ (s.heaps h).tid = t
  tid_threadHeap : ∀ h, (s.heaps h).allocated = true → (s.heaps h).tid ≠ 0 →
    s.threadHeap (s.heaps h).tid = some h
  unalloc_empty : ∀ h, (s.heaps h).allocated = false →
    (s.heaps h).tid = 0 ∧ (s.heaps h).remotePages = [] ∧ (s.heaps h).segments = []
  abandoned_nodup : s.abandonedHeaps.Nodup
  mem_abandoned_iff : ∀ h, h ∈ s.abandonedHeaps ↔
    ((s.heaps h).allocated = true ∧ (s.heaps h).tid = 0)

structure SegInv (cfg : Config) (s : State) : Prop where
  pool_nodup : s.segmentPool.Nodup
  mem_pool_iff : ∀ seg, seg ∈ s.segmentPool ↔
    ((s.segs seg).mapped = true ∧ (s.segs seg).heap = none)
  unmapped_zero : ∀ seg, (s.segs seg).mapped = false →
    (s.segs seg).registered = false ∧ (s.segs seg).heap = none ∧ (s.segs seg).owner = 0
  unowned_empty : ∀ seg, (s.segs seg).heap = none →
    (s.segs seg).owner = 0 ∧ ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false
  owned_props : ∀ seg h, (s.segs seg).heap = some h →
    (s.segs seg).mapped = true ∧ (s.segs seg).registered = true ∧
    (s.heaps h).allocated = true ∧ (s.segs seg).owner = (s.heaps h).tid
  heap_segs_nodup : ∀ h, (s.heaps h).segments.Nodup
  mem_heap_segs_iff : ∀ h seg, seg ∈ (s.heaps h).segments ↔ (s.segs seg).heap = some h
  registry_nodup : s.registry.Nodup
  mem_registry_iff : ∀ seg, seg ∈ s.registry ↔ (s.segs seg).mapped = true
  registered_iff_mapped : ∀ seg, (s.segs seg).registered = true ↔ (s.segs seg).mapped = true

structure PageBlockInv (cfg : Config) (s : State) : Prop where
  unassigned_zero : ∀ p, (s.pages p).assigned = false →
    (s.pages p).cap = 0 ∧ (s.pages p).bump = 0 ∧ (s.pages p).used = 0 ∧
    (s.pages p).free = [] ∧ (s.pages p).threadFree = [] ∧ (s.pages p).live = [] ∧
    (s.pages p).preCas = [] ∧ (s.pages p).busyThreads = [] ∧ (s.pages p).remoteBusy = 0 ∧
    (s.pages p).inFull = false ∧ (s.pages p).inRemote = false ∧ (s.pages p).inBinQueue = false
  assigned_props : ∀ p, (s.pages p).assigned = true →
    (s.pages p).purged = false ∧
    (s.pages p).cap = cfg.binCap p (s.pages p).bin ∧
    (s.pages p).bump ≤ (s.pages p).cap ∧
    (s.pages p).inBinQueue = !(s.pages p).inFull ∧
    (s.pages p).carved.Nodup ∧
    (∀ b, b ∈ (s.pages p).carved ↔ b < (s.pages p).bump) ∧
    (s.pages p).used = (s.pages p).live.length + (s.pages p).preCas.length + (s.pages p).threadFree.length ∧
    (s.pages p).used + (s.pages p).free.length = (s.pages p).bump

structure RemoteBusyInv (s : State) : Prop where
  busy_nodup : ∀ p, (s.pages p).busyThreads.Nodup
  mem_busy_iff : ∀ p t, t ∈ (s.pages p).busyThreads ↔ pcInRemoteBusy (s.pc t) p
  busy_len : ∀ p, (s.pages p).remoteBusy = (s.pages p).busyThreads.length
  preCas_nodup : ∀ p, (s.pages p).preCas.Nodup
  mem_preCas_iff : ∀ p t b, (t, b) ∈ (s.pages p).preCas ↔ pcPreCas (s.pc t) p b

structure InRemoteInv (cfg : Config) (s : State) : Prop where
  remote_nodup : ∀ h, (s.heaps h).remotePages.Nodup
  mem_remote_props : ∀ h p, p ∈ (s.heaps h).remotePages →
    (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧ (s.pages p).inRemote = true
  drainLoop_props : ∀ t h todo, s.pc t = .drainLoop h todo →
    todo.Nodup ∧ ∀ p ∈ todo,
      (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧
      (s.pages p).inRemote = true ∧ p ∉ (s.heaps h).remotePages
  drainBody_props : ∀ t h p rest,
    (s.pc t = .drainCollect h p rest ∨ s.pc t = .drainRequeue h p rest) →
    rest.Nodup ∧ p ∉ rest ∧
    (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧
    ∀ q ∈ rest,
      (s.pages q).assigned = true ∧ (s.segs (cfg.segOf q)).heap = some h ∧
      (s.pages q).inRemote = true ∧ q ∉ (s.heaps h).remotePages
  token_excl : ∀ t p, pcHoldsRemoteToken (s.pc t) p →
    (s.pages p).inRemote = true ∧
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t' h, p ∉ pcDrainTodo (s.pc t') h) ∧
    (∀ t', pcHoldsRemoteToken (s.pc t') p → t' = t)
  inRemote_source : ∀ p, (s.pages p).inRemote = true →
    (∃ h, p ∈ (s.heaps h).remotePages) ∨
    (∃ t h, p ∈ pcDrainTodo (s.pc t) h) ∨
    (∃ t, pcHoldsRemoteToken (s.pc t) p)

def pcOwnerProp (cfg : Config) (s : State) (t : ThreadId) : Prop :=
  match s.pc t with
  | .drainLoop h _ | .drainCollect h _ _ | .drainRequeue h _ _ =>
      s.threadHeap t = some h
  | .markFullCheck h p =>
      s.threadHeap t = some h ∧ (s.pages p).assigned = true ∧
      (s.segs (cfg.segOf p)).heap = some h ∧ (s.pages p).inFull = true
  | .reclaimCheck2 h p _ =>
      s.threadHeap t = some h ∧ (s.pages p).assigned = true ∧
      (s.segs (cfg.segOf p)).heap = some h ∧
      (s.pages p).used = 0 ∧ (s.pages p).remoteBusy = 0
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
  heap : HeapInv s
  seg : SegInv cfg s
  page : PageBlockInv cfg s
  busy : RemoteBusyInv s
  rem : InRemoteInv cfg s
  pc : PcInv cfg s

/-! ### Key Derived Consequences of `Inv` -/

private theorem owner_unique {cfg : Config} {s : State} (I : Inv cfg s)
    {t1 t2 h} (h1 : s.threadHeap t1 = some h) (h2 : s.threadHeap t2 = some h) :
    t1 = t2 := by
  have ⟨_, _, ht1⟩ := I.heap.threadHeap_props t1 h h1
  have ⟨_, _, ht2⟩ := I.heap.threadHeap_props t2 h h2
  rw [← ht1, ht2]

private theorem heap_owner_not_idle_contra {cfg : Config} {s : State} (I : Inv cfg s)
    {t t' h} (ht : s.threadHeap t = some h) (hidle : s.pc t = .idle)
    (ht' : s.threadHeap t' = some h) (hne : s.pc t' ≠ .idle) : False := by
  have heq := owner_unique I ht ht'
  subst heq
  exact hne hidle

private theorem seg_heap_ne_of_owner_idle {cfg : Config} {s : State} (I : Inv cfg s)
    {t t' h h'} (ht : s.threadHeap t = some h) (hidle : s.pc t = .idle)
    (ht' : s.threadHeap t' = some h') (hne : s.pc t' ≠ .idle) : h ≠ h' := by
  intro heq; subst heq
  exact heap_owner_not_idle_contra I ht hidle ht' hne

private theorem page_assigned_has_heap {cfg : Config} {s : State} (I : Inv cfg s)
    {p} (hass : (s.pages p).assigned = true) :
    ∃ h, (s.segs (cfg.segOf p)).heap = some h := by
  cases hh : (s.segs (cfg.segOf p)).heap with
  | none =>
    have ⟨_, hna⟩ := I.seg.unowned_empty (cfg.segOf p) hh
    have := hna p rfl
    rw [hass] at this; cases this
  | some h => exact ⟨h, rfl⟩

private theorem no_fr_when_quiescent {cfg : Config} {s : State} (I : Inv cfg s)
    {p} (hused : (s.pages p).used = 0) (hbusy : (s.pages p).remoteBusy = 0) :
    (s.pages p).live = [] ∧ (s.pages p).preCas = [] ∧
    (s.pages p).threadFree = [] ∧ (s.pages p).busyThreads = [] ∧
    (∀ t b, ¬pcPreCas (s.pc t) p b) ∧ (∀ t, ¬pcInRemoteBusy (s.pc t) p) ∧
    (∀ t, ¬pcHoldsRemoteToken (s.pc t) p) ∧ (∀ t, ¬pcInFreeRemote (s.pc t) p) := by
  have hblen : (s.pages p).busyThreads.length = 0 := by rw [← I.busy.busy_len p]; exact hbusy
  have hbt : (s.pages p).busyThreads = [] := List.eq_nil_of_length_eq_zero hblen
  have hlists : (s.pages p).live = [] ∧ (s.pages p).preCas = [] ∧ (s.pages p).threadFree = [] := by
    cases ha : (s.pages p).assigned with
    | false =>
      have hu := I.page.unassigned_zero p ha
      exact ⟨hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.1⟩
    | true =>
      have hp := I.page.assigned_props p ha
      have hl0 : (s.pages p).live.length = 0 := by omega
      have hpc0 : (s.pages p).preCas.length = 0 := by omega
      have htf0 : (s.pages p).threadFree.length = 0 := by omega
      exact ⟨List.eq_nil_of_length_eq_zero hl0,
             List.eq_nil_of_length_eq_zero hpc0,
             List.eq_nil_of_length_eq_zero htf0⟩
  have hnpc : ∀ t b, ¬pcPreCas (s.pc t) p b := by
    intro t b hpc
    have hmem := (I.busy.mem_preCas_iff p t b).mpr hpc
    rw [hlists.2.1] at hmem; cases hmem
  have hnbusy : ∀ t, ¬pcInRemoteBusy (s.pc t) p := by
    intro t hb
    have hmem := (I.busy.mem_busy_iff p t).mpr hb
    rw [hbt] at hmem; cases hmem
  have hntok : ∀ t, ¬pcHoldsRemoteToken (s.pc t) p := by
    intro t htok
    apply hnbusy t
    cases h : s.pc t <;> simp [pcHoldsRemoteToken, pcInRemoteBusy, h] at htok ⊢ <;> exact htok
  have hnfr : ∀ t, ¬pcInFreeRemote (s.pc t) p := by
    intro t hfr
    cases h : s.pc t with
    | frStart p' b' h' =>
      simp only [pcInFreeRemote, h] at hfr; subst hfr
      exact hnpc t b' (by simp [pcPreCas, h])
    | frNullHeapFault p' h' => exact I.pc.no_null_fault t p' h' h
    | frPushThreadFree p' b' h' =>
      simp only [pcInFreeRemote, h] at hfr; exact hnbusy t (by simp [pcInRemoteBusy, h, hfr])
    | frCheckFull p' h' =>
      simp only [pcInFreeRemote, h] at hfr; exact hnbusy t (by simp [pcInRemoteBusy, h, hfr])
    | frSwapRemote p' h' =>
      simp only [pcInFreeRemote, h] at hfr; exact hnbusy t (by simp [pcInRemoteBusy, h, hfr])
    | frReadHeap p' h' =>
      simp only [pcInFreeRemote, h] at hfr; exact hnbusy t (by simp [pcInRemoteBusy, h, hfr])
    | frPushRemotePage p' h1 h' =>
      simp only [pcInFreeRemote, h] at hfr; exact hnbusy t (by simp [pcInRemoteBusy, h, hfr])
    | frDecBusy p' h' =>
      simp only [pcInFreeRemote, h] at hfr; exact hnbusy t (by simp [pcInRemoteBusy, h, hfr])
    | _ => simp [pcInFreeRemote, h] at hfr
  exact ⟨hlists.1, hlists.2.1, hlists.2.2, hbt, hnpc, hnbusy, hntok, hnfr⟩

private theorem no_remote_when_false {cfg : Config} {s : State} (I : Inv cfg s)
    {p} (hnrem : (s.pages p).inRemote = false) :
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t h, p ∉ pcDrainTodo (s.pc t) h) ∧
    (∀ t, ¬pcHoldsRemoteToken (s.pc t) p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hmem
    have ⟨_, _, hr⟩ := I.rem.mem_remote_props h p hmem
    rw [hnrem] at hr; cases hr
  · intro t h hmem
    cases hpc : s.pc t with
    | drainLoop h' todo =>
      simp only [pcDrainTodo, hpc] at hmem
      split at hmem
      · next heq =>
        subst heq
        have ⟨_, hall⟩ := I.rem.drainLoop_props t h' todo hpc
        have ⟨_, _, hr, _⟩ := hall p hmem
        rw [hnrem] at hr; cases hr
      · cases hmem
    | drainCollect h' q rest =>
      simp only [pcDrainTodo, hpc] at hmem
      split at hmem
      · next heq =>
        subst heq
        have ⟨_, _, _, _, hall⟩ := I.rem.drainBody_props t h' q rest (Or.inl hpc)
        have ⟨_, _, hr, _⟩ := hall p hmem
        rw [hnrem] at hr; cases hr
      · cases hmem
    | drainRequeue h' q rest =>
      simp only [pcDrainTodo, hpc] at hmem
      split at hmem
      · next heq =>
        subst heq
        have ⟨_, _, _, _, hall⟩ := I.rem.drainBody_props t h' q rest (Or.inr hpc)
        have ⟨_, _, hr, _⟩ := hall p hmem
        rw [hnrem] at hr; cases hr
      · cases hmem
    | _ => simp [pcDrainTodo, hpc] at hmem
  · intro t htok
    have ⟨hr, _, _, _⟩ := I.rem.token_excl t p htok
    rw [hnrem] at hr; cases hr

private theorem page_unassigned_quiescent {cfg : Config} {s : State} (I : Inv cfg s)
    {p} (hna : (s.pages p).assigned = false) :
    (∀ t, ¬pcInFreeRemote (s.pc t) p) ∧
    (∀ h, p ∉ (s.heaps h).remotePages) ∧
    (∀ t h, p ∉ pcDrainTodo (s.pc t) h) ∧
    (∀ t, ¬pcHoldsRemoteToken (s.pc t) p) := by
  have hu := I.page.unassigned_zero p hna
  have hq := no_fr_when_quiescent I hu.2.2.1 hu.2.2.2.2.2.2.2.2.1
  have hr := no_remote_when_false I hu.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hq.2.2.2.2.2.2.2, hr.1, hr.2.1, hr.2.2⟩

private theorem not_in_reclaim_of_other_page {cfg : Config} {s : State} (I : Inv cfg s)
    {t t' h p} (ht : s.threadHeap t = some h) (hidle : s.pc t = .idle)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) :
    (∀ h' p', s.pc t' = .markFullCheck h' p' → p' ≠ p) ∧
    (∀ h' p' fl, s.pc t' = .reclaimCheck2 h' p' fl → p' ≠ p) ∧
    (∀ h' todo, s.pc t' = .drainLoop h' todo → p ∉ todo) ∧
    (∀ h' q rest, (s.pc t' = .drainCollect h' q rest ∨ s.pc t' = .drainRequeue h' q rest) → q ≠ p ∧ p ∉ rest) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h' p' hpc heq; subst heq
    have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hpc] at hop
    have hne := seg_heap_ne_of_owner_idle I ht hidle hop.1 (by rw [hpc]; simp)
    rw [hseg] at hop; cases hop.2.2.1; exact hne rfl
  · intro h' p' fl hpc heq; subst heq
    have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hpc] at hop
    have hne := seg_heap_ne_of_owner_idle I ht hidle hop.1 (by rw [hpc]; simp)
    rw [hseg] at hop; cases hop.2.2.1; exact hne rfl
  · intro h' todo hpc hmem
    have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hpc] at hop
    have hne := seg_heap_ne_of_owner_idle I ht hidle hop (by rw [hpc]; simp)
    have ⟨_, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
    have ⟨_, hs', _, _⟩ := hall p hmem
    rw [hseg] at hs'; cases hs'; exact hne rfl
  · intro h' q rest hpc
    have hne : h ≠ h' := by
      cases hpc with
      | inl h1 =>
        have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop
        exact seg_heap_ne_of_owner_idle I ht hidle hop (by rw [h1]; simp)
      | inr h2 =>
        have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, h2] at hop
        exact seg_heap_ne_of_owner_idle I ht hidle hop (by rw [h2]; simp)
    have ⟨_, _, _, hsq, hall⟩ := I.rem.drainBody_props t' h' q rest hpc
    constructor
    · intro heq; subst heq; rw [hseg] at hsq; cases hsq; exact hne rfl
    · intro hmem; have ⟨_, hsp, _, _⟩ := hall p hmem; rw [hseg] at hsp; cases hsp; exact hne rfl

/-- Initial state satisfies `Inv cfg State.init`. -/
theorem inv_init (cfg : Config) : Inv cfg State.init where
  heap :=
    { threadHeap_props := fun _ _ h => by simp [State.init] at h
      tid_threadHeap := fun _ ha _ => by simp [State.init, HeapState.init] at ha
      unalloc_empty := fun _ _ => by simp [State.init, HeapState.init]
      abandoned_nodup := by simp [State.init]
      mem_abandoned_iff := fun _ => by simp [State.init, HeapState.init] }
  seg :=
    { pool_nodup := by simp [State.init]
      mem_pool_iff := fun _ => by simp [State.init, SegState.init]
      unmapped_zero := fun _ _ => by simp [State.init, SegState.init]
      unowned_empty := fun _ _ => by simp [State.init, SegState.init, PageState.init]
      owned_props := fun _ _ h => by simp [State.init, SegState.init] at h
      heap_segs_nodup := fun _ => by simp [State.init, HeapState.init]
      mem_heap_segs_iff := fun _ _ => by simp [State.init, HeapState.init, SegState.init]
      registry_nodup := by simp [State.init]
      mem_registry_iff := fun _ => by simp [State.init, SegState.init]
      registered_iff_mapped := fun _ => by simp [State.init, SegState.init] }
  page :=
    { unassigned_zero := fun _ _ => by simp [State.init, PageState.init]
      assigned_props := fun _ ha => by simp [State.init, PageState.init] at ha }
  busy :=
    { busy_nodup := fun _ => by simp [State.init, PageState.init]
      mem_busy_iff := fun _ _ => by simp [State.init, PageState.init, pcInRemoteBusy]
      busy_len := fun _ => by simp [State.init, PageState.init]
      preCas_nodup := fun _ => by simp [State.init, PageState.init]
      mem_preCas_iff := fun _ _ _ => by simp [State.init, PageState.init, pcPreCas] }
  rem :=
    { remote_nodup := fun _ => by simp [State.init, HeapState.init]
      mem_remote_props := fun _ _ h => by simp [State.init, HeapState.init] at h
      drainLoop_props := fun _ _ _ h => by simp [State.init] at h
      drainBody_props := fun _ _ _ _ h => by rcases h with h | h <;> simp [State.init] at h
      token_excl := fun _ _ h => by simp [State.init, pcHoldsRemoteToken] at h
      inRemote_source := fun _ h => by simp [State.init, PageState.init] at h }
  pc :=
    { tid0_idle := rfl
      no_null_fault := fun _ _ _ h => by simp [State.init] at h
      fr_props := fun _ _ _ h => by simp [State.init, pcFreeRemoteOrigHeap] at h
      push_heap_eq := fun _ _ _ _ h => by simp [State.init] at h
      owner_pc := fun _ => by simp [State.init, pcOwnerProp] }

/-! ### Reusable helper for `doCollect` on a page -/

private theorem doCollect_preserves_page {cfg : Config} {s : State} (I : Inv cfg s)
    {p : PageId} (hass : (s.pages p).assigned = true) :
    let pg' := doCollect (s.pages p)
    pg'.assigned = true ∧ pg'.purged = false ∧
    pg'.bin = (s.pages p).bin ∧ pg'.cap = cfg.binCap p pg'.bin ∧
    pg'.bump ≤ pg'.cap ∧ pg'.inBinQueue = !pg'.inFull ∧
    pg'.carved.Nodup ∧ (∀ b, b ∈ pg'.carved ↔ b < pg'.bump) ∧
    pg'.used = pg'.live.length + pg'.preCas.length + pg'.threadFree.length ∧
    pg'.used + pg'.free.length = pg'.bump ∧
    pg'.inFull = (s.pages p).inFull ∧ pg'.inRemote = (s.pages p).inRemote ∧
    pg'.remoteBusy = (s.pages p).remoteBusy ∧ pg'.busyThreads = (s.pages p).busyThreads ∧
    pg'.preCas = (s.pages p).preCas := by
  have hp := I.page.assigned_props p hass
  unfold doCollect
  split
  · exact ⟨hass, hp.1, rfl, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
           hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2, rfl, rfl, rfl, rfl, rfl⟩
  · have hperm : ({ (s.pages p) with
        free := (s.pages p).threadFree ++ (s.pages p).free
        threadFree := []
        used := (s.pages p).used - (s.pages p).threadFree.length }).carved.Perm (s.pages p).carved :=
      perm_collect_fourth_to_third
    refine ⟨hass, hp.1, rfl, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hperm.nodup_iff.mpr hp.2.2.2.2.1,
      fun b => (hperm.mem_iff).trans (hp.2.2.2.2.2.1 b),
      ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [List.length_nil]; omega
    · simp only [List.length_append]; omega

private theorem doCollect_eq_self_of_used_zero {cfg : Config} {s : State} (I : Inv cfg s)
    {p : PageId} (hused : (s.pages p).used = 0) :
    doCollect (s.pages p) = s.pages p := by
  have htf : (s.pages p).threadFree = [] := by
    cases ha : (s.pages p).assigned with
    | false => exact (I.page.unassigned_zero p ha).2.2.2.2.1
    | true =>
      have hp := I.page.assigned_props p ha
      exact List.eq_nil_of_length_eq_zero (by omega)
  simp [doCollect, htf]

/-! ### Sub-invariant copy helpers (when unaffected state fields are identical) -/

private theorem heapInv_copy {s s' : State} (H : HeapInv s)
    (h1 : s'.heaps = s.heaps) (h2 : s'.threadHeap = s.threadHeap)
    (h3 : s'.abandonedHeaps = s.abandonedHeaps) : HeapInv s' where
  threadHeap_props := by rw [h1, h2]; exact H.threadHeap_props
  tid_threadHeap := by rw [h1, h2]; exact H.tid_threadHeap
  unalloc_empty := by rw [h1]; exact H.unalloc_empty
  abandoned_nodup := by rw [h3]; exact H.abandoned_nodup
  mem_abandoned_iff := by rw [h1, h3]; exact H.mem_abandoned_iff

private theorem pageBlockInv_copy {cfg : Config} {s s' : State} (P : PageBlockInv cfg s)
    (h1 : s'.pages = s.pages) : PageBlockInv cfg s' where
  unassigned_zero := by rw [h1]; exact P.unassigned_zero
  assigned_props := by rw [h1]; exact P.assigned_props

private theorem remoteBusyInv_copy {s s' : State} (B : RemoteBusyInv s)
    (h1 : s'.pages = s.pages) (h2 : s'.pc = s.pc) : RemoteBusyInv s' where
  busy_nodup := by rw [h1]; exact B.busy_nodup
  mem_busy_iff := by rw [h1, h2]; exact B.mem_busy_iff
  busy_len := by rw [h1]; exact B.busy_len
  preCas_nodup := by rw [h1]; exact B.preCas_nodup
  mem_preCas_iff := by rw [h1, h2]; exact B.mem_preCas_iff

private theorem segInv_copy {cfg : Config} {s s' : State} (S : SegInv cfg s)
    (h1 : s'.segs = s.segs) (h2 : s'.heaps = s.heaps) (h3 : s'.pages = s.pages)
    (h4 : s'.segmentPool = s.segmentPool) (h5 : s'.registry = s.registry) : SegInv cfg s' where
  pool_nodup := by rw [h4]; exact S.pool_nodup
  mem_pool_iff := by rw [h1, h4]; exact S.mem_pool_iff
  unmapped_zero := by rw [h1]; exact S.unmapped_zero
  unowned_empty := by rw [h1, h3]; exact S.unowned_empty
  owned_props := by rw [h1, h2]; exact S.owned_props
  heap_segs_nodup := by rw [h2]; exact S.heap_segs_nodup
  mem_heap_segs_iff := by rw [h1, h2]; exact S.mem_heap_segs_iff
  registry_nodup := by rw [h5]; exact S.registry_nodup
  mem_registry_iff := by rw [h1, h5]; exact S.mem_registry_iff
  registered_iff_mapped := by rw [h1]; exact S.registered_iff_mapped

/-! ### Master Helper for Idle-Owner Single-Page Updates -/

/-- Generic preservation lemma when an idle owner `t` of heap `h` updates only `s.pages p`
    on an assigned page `p` of `h`, keeping `assigned = true`, `inRemote`, `remoteBusy`,
    `busyThreads`, and `preCas` unchanged. Discharges `allocPage`, `extendFree`, `allocFast`,
    `allocSlowCollect`, `freeLocal`, and `sweepRequeueFull` cleanly. -/
private theorem inv_of_idle_owner_page_update {cfg : Config} {s : State} (I : Inv cfg s)
    {t : ThreadId} {h : HeapId} {p : PageId} {pg' : PageState}
    (hown : s.threadHeap t = some h) (hidle : s.pc t = .idle)
    (hseg : (s.segs (cfg.segOf p)).heap = some h)
    (hass' : pg'.assigned = true)
    (hrem' : pg'.inRemote = (s.pages p).inRemote)
    (hrb' : pg'.remoteBusy = (s.pages p).remoteBusy)
    (hbt' : pg'.busyThreads = (s.pages p).busyThreads)
    (hpc' : pg'.preCas = (s.pages p).preCas)
    (hblk' :
      pg'.purged = false ∧
      pg'.cap = cfg.binCap p pg'.bin ∧
      pg'.bump ≤ pg'.cap ∧
      pg'.inBinQueue = !pg'.inFull ∧
      pg'.carved.Nodup ∧
      (∀ b, b ∈ pg'.carved ↔ b < pg'.bump) ∧
      pg'.used = pg'.live.length + pg'.preCas.length + pg'.threadFree.length ∧
      pg'.used + pg'.free.length = pg'.bump) :
    Inv cfg { s with pages := upd s.pages p pg' } := by
  have hno := fun t' => not_in_reclaim_of_other_page I hown hidle hseg (t' := t')
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup
          mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := by
            intro seg hnone
            refine ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => ?_⟩
            by_cases hqp : q = p
            · subst hqp; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
            · simp only [upd_other _ _ _ _ hqp]
              exact (I.seg.unowned_empty seg hnone).2 q hq
          owned_props := I.seg.owned_props
          heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff
          registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := by
            intro q hna
            by_cases hqp : q = p
            · subst hqp; simp [hass'] at hna
            · simp only [upd_other _ _ _ _ hqp] at hna ⊢
              exact I.page.unassigned_zero q hna
          assigned_props := by
            intro q ha
            by_cases hqp : q = p
            · subst hqp; simp only [upd_same]; exact hblk'
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢
              exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hbt']; exact I.busy.busy_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hbt']; exact I.busy.mem_busy_iff p t'
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hrb', hbt']; exact I.busy.busy_len p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hpc']; exact I.busy.preCas_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hpc']; exact I.busy.mem_preCas_iff p t' b
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hmem => by
            have ⟨ha, hs', hr⟩ := I.rem.mem_remote_props h' q hmem
            by_cases hqp : q = p
            · rw [hqp] at hs' hr ⊢; simp only [upd_same, hass', hrem']; exact ⟨trivial, hs', hr⟩
            · simp only [upd_other _ _ _ _ hqp]; exact ⟨ha, hs', hr⟩
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun q hmem => ?_⟩
            have hne : q ≠ p := fun heq => (hno t').2.2.1 h' todo hpc (heq ▸ hmem)
            simp only [upd_other _ _ _ _ hne]; exact hall q hmem
          drainBody_props := fun t' h' q rest hpc => by
            have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q rest hpc
            have ⟨hneq, hnr⟩ := (hno t').2.2.2 h' q rest hpc
            refine ⟨hnd, hnq, ?_, hsq, fun r hr => ?_⟩
            · simp only [upd_other _ _ _ _ hneq]; exact ha
            · have hner : r ≠ p := fun heq => hnr (heq ▸ hr)
              simp only [upd_other _ _ _ _ hner]; exact hall r hr
          token_excl := fun t' q htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
            refine ⟨?_, h1, h2, h3⟩
            by_cases hqp : q = p
            · rw [hqp] at hr ⊢; simp only [upd_same, hrem']; exact hr
            · simp only [upd_other _ _ _ _ hqp]; exact hr
          inRemote_source := fun q hr => by
            apply I.rem.inRemote_source q
            by_cases hqp : q = p
            · rw [hqp] at hr ⊢; simp only [upd_same, hrem'] at hr; exact hr
            · simp only [upd_other _ _ _ _ hqp] at hr; exact hr }
      pc :=
        { tid0_idle := I.pc.tid0_idle
          no_null_fault := I.pc.no_null_fault
          fr_props := fun t' q origH hfr => by
            have ⟨ht', hs', ho', ha'⟩ := I.pc.fr_props t' q origH hfr
            refine ⟨ht', hs', ho', ?_⟩
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hass']
            · simp only [upd_other _ _ _ _ hqp]; exact ha'
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            simp only [pcOwnerProp] at hop ⊢
            cases hpc : s.pc t' with
            | markFullCheck h' q =>
              simp only [hpc] at hop ⊢
              have hne := (hno t').1 h' q hpc
              simp only [upd_other _ _ _ _ hne]; exact hop
            | reclaimCheck2 h' q fl =>
              simp only [hpc] at hop ⊢
              have hne := (hno t').2.1 h' q fl hpc
              simp only [upd_other _ _ _ _ hne]; exact hop
            | drainLoop h' todo => simp only [hpc] at hop ⊢; exact hop
            | drainCollect h' q rest => simp only [hpc] at hop ⊢; exact hop
            | drainRequeue h' q rest => simp only [hpc] at hop ⊢; exact hop
            | _ => trivial } }

/-! ### Preservation Lemmas: Group 1 (Heap Lifecycle) -/

private theorem inv_createHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hnone : s.threadHeap t = none)
    (hunalloc : (s.heaps h).allocated = false) :
    Inv cfg (stCreateHeap t h s) := by
  have ⟨htid0, hrem0, hseg0⟩ := I.heap.unalloc_empty h hunalloc
  have hnot_ab : h ∉ s.abandonedHeaps := by
    intro hm; have ⟨ha, _⟩ := (I.heap.mem_abandoned_iff h).mp hm; rw [hunalloc] at ha; cases ha
  have hno_seg : ∀ seg, (s.segs seg).heap ≠ some h := by
    intro seg hsh; have ⟨_, _, ha, _⟩ := I.seg.owned_props seg h hsh; rw [hunalloc] at ha; cases ha
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            by_cases htt : t' = t
            · rw [htt] at hth ⊢; simp only [stCreateHeap, upd_same] at hth; cases hth
              simp [stCreateHeap, upd_same, ht]
            · simp only [stCreateHeap, upd_other _ _ _ _ htt] at hth
              have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
              have hne : h' ≠ h := by intro heq; rw [heq] at ha'; rw [hunalloc] at ha'; cases ha'
              simp only [stCreateHeap, upd_other _ _ _ _ hne]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              have hth := I.heap.tid_threadHeap h' ha' htid'
              have hne : (s.heaps h').tid ≠ t := by intro heq; rw [heq, hnone] at hth; cases hth
              simp only [upd_other _ _ _ _ hne]; exact hth
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stCreateHeap, upd_same] at hua'
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hnot_ab, ht]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero, unowned_empty := I.seg.unowned_empty
          owned_props := fun seg h' hsh => by
            have hne : h' ≠ h := fun heq => hno_seg seg (heq ▸ hsh)
            simp only [stCreateHeap, upd_other _ _ _ _ hne]; exact I.seg.owned_props seg h' hsh
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hseg0]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hseg0, hno_seg seg]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup, mem_registry_iff := I.seg.mem_registry_iff
          registered_iff_mapped := I.seg.registered_iff_mapped }
      page := pageBlockInv_copy I.page rfl
      busy := remoteBusyInv_copy I.busy rfl rfl
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hrem0]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            by_cases hhh : h' = h
            · rw [hhh] at hm; simp [stCreateHeap, upd_same, hrem0] at hm
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh] at hm
              exact I.rem.mem_remote_props h' p hm
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun p hm => ?_⟩
            have ⟨ha, hsh, hr, hnr⟩ := hall p hm
            have hne : h' ≠ h := fun heq => hno_seg (cfg.segOf p) (heq ▸ hsh)
            simp only [stCreateHeap, upd_other _ _ _ _ hne]; exact ⟨ha, hsh, hr, hnr⟩
          drainBody_props := fun t' h' p rest hpc => by
            have ⟨hnd, hnp, ha, hsp, hall⟩ := I.rem.drainBody_props t' h' p rest hpc
            have hne : h' ≠ h := fun heq => hno_seg (cfg.segOf p) (heq ▸ hsp)
            refine ⟨hnd, hnp, ha, hsp, fun q hq => ?_⟩
            simp only [stCreateHeap, upd_other _ _ _ _ hne]; exact hall q hq
          token_excl := fun t' p htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
            refine ⟨hr, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp [stCreateHeap, upd_same, hrem0]
            · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact h1 h'
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm; rw [hrem0] at hm; cases hm
              · simp only [stCreateHeap, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := I.pc.fr_props, push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            by_cases htt : t' = t
            · rw [htt]; simp [stCreateHeap, pcOwnerProp, hidle]
            · simp only [stCreateHeap, pcOwnerProp] at hop ⊢
              cases hpc : s.pc t' <;> simp only [hpc, upd_other _ _ _ _ htt] at hop ⊢ <;> exact hop } }

private theorem inv_abandonHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h) :
    Inv cfg (stAbandonHeap t h s) := by
  have ⟨_, halloc, htid⟩ := I.heap.threadHeap_props t h hown
  have hnot_ab : h ∉ s.abandonedHeaps := by
    intro hm; have ⟨_, h0⟩ := (I.heap.mem_abandoned_iff h).mp hm; rw [htid] at h0; exact ht h0
  have hheap_eq : ∀ seg, ((stAbandonHeap t h s).segs seg).heap = (s.segs seg).heap := by
    intro seg; simp only [stAbandonHeap]; split <;> rfl
  have hmap_eq : ∀ seg, ((stAbandonHeap t h s).segs seg).mapped = (s.segs seg).mapped := by
    intro seg; simp only [stAbandonHeap]; split <;> rfl
  have hreg_eq : ∀ seg, ((stAbandonHeap t h s).segs seg).registered = (s.segs seg).registered := by
    intro seg; simp only [stAbandonHeap]; split <;> rfl
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            by_cases htt : t' = t
            · rw [htt] at hth; simp [stAbandonHeap, upd_same] at hth
            · simp only [stAbandonHeap, upd_other _ _ _ _ htt] at hth
              have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
              have hne : h' ≠ h := fun heq => htt (owner_unique I (heq ▸ hth) hown)
              simp only [stAbandonHeap, upd_other _ _ _ _ hne]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh] at htid'; simp [stAbandonHeap, upd_same] at htid'
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              have hth := I.heap.tid_threadHeap h' ha' htid'
              have hne : (s.heaps h').tid ≠ t := by
                intro heq; rw [heq, hown] at hth; cases hth; exact hhh rfl
              simp only [upd_other _ _ _ _ hne]; exact hth
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stAbandonHeap, upd_same, halloc] at hua'
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := List.nodup_cons.mpr ⟨hnot_ab, I.heap.abandoned_nodup⟩
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stAbandonHeap, upd_same, halloc]
            · simp only [stAbandonHeap, List.mem_cons, hhh, false_or, upd_other _ _ _ _ hhh]
              exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup
          mem_pool_iff := fun seg => by
            rw [hmap_eq, hheap_eq]; exact I.seg.mem_pool_iff seg
          unmapped_zero := fun seg hum => by
            rw [hmap_eq] at hum
            have ⟨hr, hh, ho⟩ := I.seg.unmapped_zero seg hum
            rw [hreg_eq, hheap_eq]
            refine ⟨hr, hh, ?_⟩
            simp [stAbandonHeap, hh, ho]
          unowned_empty := fun seg hnone => by
            rw [hheap_eq] at hnone
            have ⟨ho, ha⟩ := I.seg.unowned_empty seg hnone
            exact ⟨by simp [stAbandonHeap, hnone, ho], ha⟩
          owned_props := fun seg h' hsh => by
            rw [hheap_eq] at hsh
            have ⟨hm, hr, ha, ho⟩ := I.seg.owned_props seg h' hsh
            rw [hmap_eq, hreg_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hsh ha ⊢; simp [stAbandonHeap, hsh, hm, hr, ha]
            · simp only [stAbandonHeap, hsh, Option.some.injEq, hhh, ↓reduceIte, upd_other _ _ _ _ hhh]
              exact ⟨hm, hr, ha, ho⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact I.seg.heap_segs_nodup h
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact I.seg.mem_heap_segs_iff h seg
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg => by rw [hmap_eq]; exact I.seg.mem_registry_iff seg
          registered_iff_mapped := fun seg => by rw [hreg_eq, hmap_eq]; exact I.seg.registered_iff_mapped seg }
      page := pageBlockInv_copy I.page rfl
      busy := remoteBusyInv_copy I.busy rfl rfl
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact I.rem.remote_nodup h
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hm ⊢; simp only [stAbandonHeap, upd_same] at hm; exact I.rem.mem_remote_props h p hm
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh] at hm; exact I.rem.mem_remote_props h' p hm
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun p hm => ?_⟩
            have ⟨ha, hs', hr, hnr⟩ := hall p hm
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hs' hnr ⊢; simp only [stAbandonHeap, upd_same]; exact ⟨ha, hs', hr, hnr⟩
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact ⟨ha, hs', hr, hnr⟩
          drainBody_props := fun t' h' p rest hpc => by
            have ⟨hnd, hnp, ha, hsp, hall⟩ := I.rem.drainBody_props t' h' p rest hpc
            rw [hheap_eq]
            refine ⟨hnd, hnp, ha, hsp, fun q hq => ?_⟩
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hall ⊢; simp only [stAbandonHeap, upd_same]; exact hall q hq
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact hall q hq
          token_excl := fun t' p htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
            refine ⟨hr, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAbandonHeap, upd_same]; exact h1 h
            · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact h1 h'
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stAbandonHeap, upd_same]; exact hm
              · simp only [stAbandonHeap, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' p origH hfr => by
            have ⟨ht', hsh, ho', ha'⟩ := I.pc.fr_props t' p origH hfr
            refine ⟨ht', by rw [hheap_eq]; exact hsh, ?_, ha'⟩
            simp only [stAbandonHeap]
            split
            · exact fun h0 => ht' h0.symm
            · exact ho'
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            by_cases htt : t' = t
            · rw [htt]; simp [stAbandonHeap, pcOwnerProp, hidle]
            · unfold pcOwnerProp at hop ⊢
              have hpc_eq : (stAbandonHeap t h s).pc t' = s.pc t' := rfl
              rw [hpc_eq]
              cases hpc : s.pc t' with
              | markFullCheck h' p =>
                simp only [hpc] at hop ⊢
                rw [hheap_eq]; simp only [stAbandonHeap, upd_other _ _ _ _ htt]; exact hop
              | reclaimCheck2 h' p fl =>
                simp only [hpc] at hop ⊢
                rw [hheap_eq]; simp only [stAbandonHeap, upd_other _ _ _ _ htt]; exact hop
              | drainLoop h' todo =>
                simp only [hpc] at hop ⊢; simp only [stAbandonHeap, upd_other _ _ _ _ htt]; exact hop
              | drainCollect h' q rest =>
                simp only [hpc] at hop ⊢; simp only [stAbandonHeap, upd_other _ _ _ _ htt]; exact hop
              | drainRequeue h' q rest =>
                simp only [hpc] at hop ⊢; simp only [stAbandonHeap, upd_other _ _ _ _ htt]; exact hop
              | _ => trivial } }

private theorem inv_adoptHeap {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hnone : s.threadHeap t = none)
    (hab : h ∈ s.abandonedHeaps) :
    Inv cfg (stAdoptHeap t h s) := by
  have ⟨halloc, htid0⟩ := (I.heap.mem_abandoned_iff h).mp hab
  have hheap_eq : ∀ seg, ((stAdoptHeap t h s).segs seg).heap = (s.segs seg).heap := by
    intro seg; simp only [stAdoptHeap]; split <;> rfl
  have hmap_eq : ∀ seg, ((stAdoptHeap t h s).segs seg).mapped = (s.segs seg).mapped := by
    intro seg; simp only [stAdoptHeap]; split <;> rfl
  have hreg_eq : ∀ seg, ((stAdoptHeap t h s).segs seg).registered = (s.segs seg).registered := by
    intro seg; simp only [stAdoptHeap]; split <;> rfl
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            by_cases htt : t' = t
            · rw [htt] at hth ⊢; simp only [stAdoptHeap, upd_same] at hth; cases hth
              simp [stAdoptHeap, upd_same, ht, halloc]
            · simp only [stAdoptHeap, upd_other _ _ _ _ htt] at hth
              have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
              have hne : h' ≠ h := by intro heq; rw [heq, htid0] at htid'; exact ht' htid'.symm
              simp only [stAdoptHeap, upd_other _ _ _ _ hne]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stAdoptHeap, upd_same]
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              have hth := I.heap.tid_threadHeap h' ha' htid'
              have hne : (s.heaps h').tid ≠ t := by intro heq; rw [heq, hnone] at hth; cases hth
              simp only [upd_other _ _ _ _ hne]; exact hth
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stAdoptHeap, upd_same, halloc] at hua'
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup.erase h
          mem_abandoned_iff := fun h' => by
            simp only [stAdoptHeap]
            rw [I.heap.abandoned_nodup.mem_erase_iff]
            by_cases hhh : h' = h
            · rw [hhh]; simp [upd_same, ht]
            · simp only [ne_eq, hhh, not_false_eq_true, true_and, upd_other _ _ _ _ hhh]
              exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup
          mem_pool_iff := fun seg => by rw [hmap_eq, hheap_eq]; exact I.seg.mem_pool_iff seg
          unmapped_zero := fun seg hum => by
            rw [hmap_eq] at hum
            have ⟨hr, hh, ho⟩ := I.seg.unmapped_zero seg hum
            rw [hreg_eq, hheap_eq]
            exact ⟨hr, hh, by simp [stAdoptHeap, hh, ho]⟩
          unowned_empty := fun seg hnone' => by
            rw [hheap_eq] at hnone'
            have ⟨ho, ha⟩ := I.seg.unowned_empty seg hnone'
            exact ⟨by simp [stAdoptHeap, hnone', ho], ha⟩
          owned_props := fun seg h' hsh => by
            rw [hheap_eq] at hsh
            have ⟨hm, hr, ha, ho⟩ := I.seg.owned_props seg h' hsh
            rw [hmap_eq, hreg_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hsh ha ⊢; simp [stAdoptHeap, hsh, hm, hr, ha]
            · simp only [stAdoptHeap, hsh, Option.some.injEq, hhh, ↓reduceIte, upd_other _ _ _ _ hhh]
              exact ⟨hm, hr, ha, ho⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact I.seg.heap_segs_nodup h
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg => by
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact I.seg.mem_heap_segs_iff h seg
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact I.seg.mem_heap_segs_iff h' seg
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg => by rw [hmap_eq]; exact I.seg.mem_registry_iff seg
          registered_iff_mapped := fun seg => by rw [hreg_eq, hmap_eq]; exact I.seg.registered_iff_mapped seg }
      page := pageBlockInv_copy I.page rfl
      busy := remoteBusyInv_copy I.busy rfl rfl
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact I.rem.remote_nodup h
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hm ⊢; simp only [stAdoptHeap, upd_same] at hm; exact I.rem.mem_remote_props h p hm
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh] at hm; exact I.rem.mem_remote_props h' p hm
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun p hm => ?_⟩
            have ⟨ha, hs', hr, hnr⟩ := hall p hm
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hs' hnr ⊢; simp only [stAdoptHeap, upd_same]; exact ⟨ha, hs', hr, hnr⟩
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact ⟨ha, hs', hr, hnr⟩
          drainBody_props := fun t' h' p rest hpc => by
            have ⟨hnd, hnp, ha, hsp, hall⟩ := I.rem.drainBody_props t' h' p rest hpc
            rw [hheap_eq]
            refine ⟨hnd, hnp, ha, hsp, fun q hq => ?_⟩
            rw [hheap_eq]
            by_cases hhh : h' = h
            · rw [hhh] at hall ⊢; simp only [stAdoptHeap, upd_same]; exact hall q hq
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact hall q hq
          token_excl := fun t' p htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
            refine ⟨hr, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAdoptHeap, upd_same]; exact h1 h
            · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact h1 h'
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stAdoptHeap, upd_same]; exact hm
              · simp only [stAdoptHeap, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' p origH hfr => by
            have ⟨ht', hsh, ho', ha'⟩ := I.pc.fr_props t' p origH hfr
            refine ⟨ht', by rw [hheap_eq]; exact hsh, ?_, ha'⟩
            simp only [stAdoptHeap]
            split
            · intro heq; simp only at heq
              have hpc_eq : s.pc t' = .idle := by rw [← heq]; exact hidle
              simp [stAdoptHeap, pcFreeRemoteOrigHeap, hpc_eq] at hfr
            · exact ho'
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            by_cases htt : t' = t
            · rw [htt]; simp [stAdoptHeap, pcOwnerProp, hidle]
            · unfold pcOwnerProp at hop ⊢
              have hpc_eq : (stAdoptHeap t h s).pc t' = s.pc t' := rfl
              rw [hpc_eq]
              cases hpc : s.pc t' with
              | markFullCheck h' p =>
                simp only [hpc] at hop ⊢
                rw [hheap_eq]; simp only [stAdoptHeap, upd_other _ _ _ _ htt]; exact hop
              | reclaimCheck2 h' p fl =>
                simp only [hpc] at hop ⊢
                rw [hheap_eq]; simp only [stAdoptHeap, upd_other _ _ _ _ htt]; exact hop
              | drainLoop h' todo =>
                simp only [hpc] at hop ⊢; simp only [stAdoptHeap, upd_other _ _ _ _ htt]; exact hop
              | drainCollect h' q rest =>
                simp only [hpc] at hop ⊢; simp only [stAdoptHeap, upd_other _ _ _ _ htt]; exact hop
              | drainRequeue h' q rest =>
                simp only [hpc] at hop ⊢; simp only [stAdoptHeap, upd_other _ _ _ _ htt]; exact hop
              | _ => trivial } }

/-! ### Preservation Lemmas: Group 2 (Segment & Purge Lifecycle) -/

private theorem inv_allocFreshSegment {cfg : Config} {s : State} (I : Inv cfg s)
    {t h seg} (hown : s.threadHeap t = some h) (hunmapped : (s.segs seg).mapped = false) :
    Inv cfg (stAllocFreshSegment t h seg s) := by
  have ⟨_, halloc, htid⟩ := I.heap.threadHeap_props t h hown
  have ⟨_, hnone, _⟩ := I.seg.unmapped_zero seg hunmapped
  have hnot_pool : seg ∉ s.segmentPool := by
    intro hm; have ⟨hmp, _⟩ := (I.seg.mem_pool_iff seg).mp hm; rw [hunmapped] at hmp; cases hmp
  have hnot_reg : seg ∉ s.registry := by
    intro hm; have hmp := (I.seg.mem_registry_iff seg).mp hm; rw [hunmapped] at hmp; cases hmp
  have hnot_hseg : seg ∉ (s.heaps h).segments := by
    intro hm; have hsh := (I.seg.mem_heap_segs_iff h seg).mp hm; rw [hnone] at hsh; cases hsh
  have hall_unass : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false :=
    (I.seg.unowned_empty seg hnone).2
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stAllocFreshSegment, upd_same]; exact ⟨ht', ha', htid'⟩
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stAllocFreshSegment, upd_same] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h ha' htid'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h' ha' htid'
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stAllocFreshSegment, upd_same, halloc] at hua'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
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
          unmapped_zero := fun seg' hum' => by
            by_cases hss : seg' = seg
            · rw [hss] at hum'; simp [stAllocFreshSegment, upd_same] at hum'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss] at hum' ⊢
              exact I.seg.unmapped_zero seg' hum'
          unowned_empty := fun seg' hnone' => by
            by_cases hss : seg' = seg
            · rw [hss] at hnone'; simp [stAllocFreshSegment, upd_same] at hnone'
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss] at hnone' ⊢
              exact I.seg.unowned_empty seg' hnone'
          owned_props := fun seg' h' hsh => by
            by_cases hss : seg' = seg
            · rw [hss] at hsh ⊢; simp only [stAllocFreshSegment, upd_same] at hsh; cases hsh
              simp [stAllocFreshSegment, upd_same, halloc, htid]
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss] at hsh ⊢
              have ⟨hm, hr, ha, ho⟩ := I.seg.owned_props seg' h' hsh
              by_cases hhh : h' = h
              · rw [hhh] at ha ho ⊢; simp only [upd_same]; exact ⟨hm, hr, ha, ho⟩
              · simp only [upd_other _ _ _ _ hhh]; exact ⟨hm, hr, ha, ho⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]
              exact List.nodup_cons.mpr ⟨hnot_hseg, I.seg.heap_segs_nodup h⟩
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg' => by
            by_cases hhh : h' = h
            · rw [hhh]
              by_cases hss : seg' = seg
              · rw [hss]; simp [stAllocFreshSegment, upd_same]
              · simp only [stAllocFreshSegment, upd_same, List.mem_cons, hss, false_or, upd_other _ _ _ _ hss]
                exact I.seg.mem_heap_segs_iff h seg'
            · by_cases hss : seg' = seg
              · rw [hss]
                simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh, upd_same, Option.some.injEq]
                constructor
                · intro hm; have hsh := (I.seg.mem_heap_segs_iff h' seg).mp hm; rw [hnone] at hsh; cases hsh
                · intro heq; exact absurd heq.symm hhh
              · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh, upd_other _ _ _ _ hss]
                exact I.seg.mem_heap_segs_iff h' seg'
          registry_nodup := List.nodup_cons.mpr ⟨hnot_reg, I.seg.registry_nodup⟩
          mem_registry_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stAllocFreshSegment, upd_same]
            · simp only [stAllocFreshSegment, List.mem_cons, hss, false_or, upd_other _ _ _ _ hss]
              exact I.seg.mem_registry_iff seg'
          registered_iff_mapped := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stAllocFreshSegment, upd_same]
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hss]
              exact I.seg.registered_iff_mapped seg' }
      page := pageBlockInv_copy I.page rfl
      busy := remoteBusyInv_copy I.busy rfl rfl
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]; exact I.rem.remote_nodup h
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            have hm' : p ∈ (s.heaps h').remotePages := by
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simpa [stAllocFreshSegment, upd_same] using hm
              · simpa [stAllocFreshSegment, upd_other _ _ _ _ hhh] using hm
            have ⟨ha, hsp, hr⟩ := I.rem.mem_remote_props h' p hm'
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact ⟨ha, hsp, hr⟩
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun p hm => ?_⟩
            have ⟨ha, hsp, hr, hnr⟩ := hall p hm
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            refine ⟨ha, by simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact hsp, hr, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stAllocFreshSegment, upd_same]; exact hnr
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact hnr
          drainBody_props := fun t' h' p rest hpc => by
            have ⟨hnd, hnp, ha, hsp, hall⟩ := I.rem.drainBody_props t' h' p rest hpc
            have hnep : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            refine ⟨hnd, hnp, ha, by simp only [stAllocFreshSegment, upd_other _ _ _ _ hnep]; exact hsp,
              fun q hq => ?_⟩
            have ⟨haq, hsq, hrq, hnrq⟩ := hall q hq
            have hneq : cfg.segOf q ≠ seg := fun heq => by have := hall_unass q heq; rw [haq] at this; cases this
            refine ⟨haq, by simp only [stAllocFreshSegment, upd_other _ _ _ _ hneq]; exact hsq, hrq, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnrq ⊢; simp only [stAllocFreshSegment, upd_same]; exact hnrq
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact hnrq
          token_excl := fun t' p htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
            refine ⟨hr, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stAllocFreshSegment, upd_same]; exact h1 h
            · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact h1 h'
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stAllocFreshSegment, upd_same]; exact hm
              · simp only [stAllocFreshSegment, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' p origH hfr => by
            have ⟨ht', hsp, ho', ha'⟩ := I.pc.fr_props t' p origH hfr
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha'] at this; cases this
            simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact ⟨ht', hsp, ho', ha'⟩
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            unfold pcOwnerProp at hop ⊢
            have hpc_eq : (stAllocFreshSegment t h seg s).pc t' = s.pc t' := rfl
            rw [hpc_eq]
            cases hpc : s.pc t' with
            | markFullCheck h' p =>
              simp only [hpc] at hop ⊢
              have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [hop.2.1] at this; cases this
              simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact hop
            | reclaimCheck2 h' p fl =>
              simp only [hpc] at hop ⊢
              have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [hop.2.1] at this; cases this
              simp only [stAllocFreshSegment, upd_other _ _ _ _ hne]; exact hop
            | drainLoop h' todo => simp only [hpc] at hop ⊢; exact hop
            | drainCollect h' q rest => simp only [hpc] at hop ⊢; exact hop
            | drainRequeue h' q rest => simp only [hpc] at hop ⊢; exact hop
            | _ => trivial } }

private theorem inv_takeSegmentFromPool {cfg : Config} {s : State} (I : Inv cfg s)
    {t h seg} (hown : s.threadHeap t = some h) (hpool : seg ∈ s.segmentPool) :
    Inv cfg (stTakeSegmentFromPool t h seg s) := by
  have ⟨_, halloc, htid⟩ := I.heap.threadHeap_props t h hown
  have ⟨hmapped, hnone⟩ := (I.seg.mem_pool_iff seg).mp hpool
  have hreg : (s.segs seg).registered = true := (I.seg.registered_iff_mapped seg).mpr hmapped
  have hnot_hseg : seg ∉ (s.heaps h).segments := by
    intro hm; have hsh := (I.seg.mem_heap_segs_iff h seg).mp hm; rw [hnone] at hsh; cases hsh
  have hall_unass : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false :=
    (I.seg.unowned_empty seg hnone).2
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stTakeSegmentFromPool, upd_same]; exact ⟨ht', ha', htid'⟩
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stTakeSegmentFromPool, upd_same] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h ha' htid'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h' ha' htid'
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stTakeSegmentFromPool, upd_same, halloc] at hua'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup.erase seg
          mem_pool_iff := fun seg' => by
            simp only [stTakeSegmentFromPool]
            rw [I.seg.pool_nodup.mem_erase_iff]
            by_cases hss : seg' = seg
            · rw [hss]; simp [upd_same]
            · simp only [ne_eq, hss, not_false_eq_true, true_and, upd_other _ _ _ _ hss]
              exact I.seg.mem_pool_iff seg'
          unmapped_zero := fun seg' hum' => by
            by_cases hss : seg' = seg
            · rw [hss] at hum'; simp [stTakeSegmentFromPool, upd_same, hmapped] at hum'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss] at hum' ⊢
              exact I.seg.unmapped_zero seg' hum'
          unowned_empty := fun seg' hnone' => by
            by_cases hss : seg' = seg
            · rw [hss] at hnone'; simp [stTakeSegmentFromPool, upd_same] at hnone'
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss] at hnone' ⊢
              exact I.seg.unowned_empty seg' hnone'
          owned_props := fun seg' h' hsh => by
            by_cases hss : seg' = seg
            · rw [hss] at hsh ⊢; simp only [stTakeSegmentFromPool, upd_same] at hsh; cases hsh
              simp [stTakeSegmentFromPool, upd_same, hmapped, hreg, halloc, htid]
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss] at hsh ⊢
              have ⟨hm, hr, ha, ho⟩ := I.seg.owned_props seg' h' hsh
              by_cases hhh : h' = h
              · rw [hhh] at ha ho ⊢; simp only [upd_same]; exact ⟨hm, hr, ha, ho⟩
              · simp only [upd_other _ _ _ _ hhh]; exact ⟨hm, hr, ha, ho⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]
              exact List.nodup_cons.mpr ⟨hnot_hseg, I.seg.heap_segs_nodup h⟩
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg' => by
            by_cases hhh : h' = h
            · rw [hhh]
              by_cases hss : seg' = seg
              · rw [hss]; simp [stTakeSegmentFromPool, upd_same]
              · simp only [stTakeSegmentFromPool, upd_same, List.mem_cons, hss, false_or, upd_other _ _ _ _ hss]
                exact I.seg.mem_heap_segs_iff h seg'
            · by_cases hss : seg' = seg
              · rw [hss]
                simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh, upd_same, Option.some.injEq]
                constructor
                · intro hm; have hsh := (I.seg.mem_heap_segs_iff h' seg).mp hm; rw [hnone] at hsh; cases hsh
                · intro heq; exact absurd heq.symm hhh
              · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh, upd_other _ _ _ _ hss]
                exact I.seg.mem_heap_segs_iff h' seg'
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stTakeSegmentFromPool, upd_same]; exact I.seg.mem_registry_iff seg
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss]; exact I.seg.mem_registry_iff seg'
          registered_iff_mapped := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stTakeSegmentFromPool, upd_same]; exact I.seg.registered_iff_mapped seg
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hss]; exact I.seg.registered_iff_mapped seg' }
      page := pageBlockInv_copy I.page rfl
      busy := remoteBusyInv_copy I.busy rfl rfl
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]; exact I.rem.remote_nodup h
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            have hm' : p ∈ (s.heaps h').remotePages := by
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simpa [stTakeSegmentFromPool, upd_same] using hm
              · simpa [stTakeSegmentFromPool, upd_other _ _ _ _ hhh] using hm
            have ⟨ha, hsp, hr⟩ := I.rem.mem_remote_props h' p hm'
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact ⟨ha, hsp, hr⟩
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun p hm => ?_⟩
            have ⟨ha, hsp, hr, hnr⟩ := hall p hm
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            refine ⟨ha, by simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact hsp, hr, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stTakeSegmentFromPool, upd_same]; exact hnr
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact hnr
          drainBody_props := fun t' h' p rest hpc => by
            have ⟨hnd, hnp, ha, hsp, hall⟩ := I.rem.drainBody_props t' h' p rest hpc
            have hnep : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            refine ⟨hnd, hnp, ha, by simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hnep]; exact hsp,
              fun q hq => ?_⟩
            have ⟨haq, hsq, hrq, hnrq⟩ := hall q hq
            have hneq : cfg.segOf q ≠ seg := fun heq => by have := hall_unass q heq; rw [haq] at this; cases this
            refine ⟨haq, by simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hneq]; exact hsq, hrq, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnrq ⊢; simp only [stTakeSegmentFromPool, upd_same]; exact hnrq
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact hnrq
          token_excl := fun t' p htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
            refine ⟨hr, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stTakeSegmentFromPool, upd_same]; exact h1 h
            · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact h1 h'
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stTakeSegmentFromPool, upd_same]; exact hm
              · simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' p origH hfr => by
            have ⟨ht', hsp, ho', ha'⟩ := I.pc.fr_props t' p origH hfr
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha'] at this; cases this
            simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact ⟨ht', hsp, ho', ha'⟩
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            unfold pcOwnerProp at hop ⊢
            have hpc_eq : (stTakeSegmentFromPool t h seg s).pc t' = s.pc t' := rfl
            rw [hpc_eq]
            cases hpc : s.pc t' with
            | markFullCheck h' p =>
              simp only [hpc] at hop ⊢
              have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [hop.2.1] at this; cases this
              simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact hop
            | reclaimCheck2 h' p fl =>
              simp only [hpc] at hop ⊢
              have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [hop.2.1] at this; cases this
              simp only [stTakeSegmentFromPool, upd_other _ _ _ _ hne]; exact hop
            | drainLoop h' todo => simp only [hpc] at hop ⊢; exact hop
            | drainCollect h' q rest => simp only [hpc] at hop ⊢; exact hop
            | drainRequeue h' q rest => simp only [hpc] at hop ⊢; exact hop
            | _ => trivial } }

private theorem inv_poolEmptySegment {cfg : Config} {s : State} (I : Inv cfg s)
    {h seg} (hseg : seg ∈ (s.heaps h).segments)
    (hempty : ∀ p ∈ cfg.segPages seg, (s.pages p).assigned = false) :
    Inv cfg (stPoolEmptySegment h seg s) := by
  have hsh : (s.segs seg).heap = some h := (I.seg.mem_heap_segs_iff h seg).mp hseg
  have ⟨hmapped, _, halloc, _⟩ := I.seg.owned_props seg h hsh
  have hnot_pool : seg ∉ s.segmentPool := by
    intro hm; have ⟨_, hnone⟩ := (I.seg.mem_pool_iff seg).mp hm; rw [hsh] at hnone; cases hnone
  have hall_unass : ∀ p, cfg.segOf p = seg → (s.pages p).assigned = false :=
    fun p hp => hempty p ((cfg.mem_segPages_iff seg p).mpr hp)
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stPoolEmptySegment, upd_same]; exact ⟨ht', ha', htid'⟩
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stPoolEmptySegment, upd_same] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h ha' htid'
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h' ha' htid'
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stPoolEmptySegment, upd_same, halloc] at hua'
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := List.nodup_cons.mpr ⟨hnot_pool, I.seg.pool_nodup⟩
          mem_pool_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp [stPoolEmptySegment, upd_same, hmapped]
            · simp only [stPoolEmptySegment, List.mem_cons, hss, false_or, upd_other _ _ _ _ hss]
              exact I.seg.mem_pool_iff seg'
          unmapped_zero := fun seg' hum' => by
            by_cases hss : seg' = seg
            · rw [hss] at hum'; simp [stPoolEmptySegment, upd_same, hmapped] at hum'
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss] at hum' ⊢
              exact I.seg.unmapped_zero seg' hum'
          unowned_empty := fun seg' hnone' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stPoolEmptySegment, upd_same]; exact ⟨trivial, hall_unass⟩
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss] at hnone' ⊢
              exact I.seg.unowned_empty seg' hnone'
          owned_props := fun seg' h' hsh' => by
            by_cases hss : seg' = seg
            · rw [hss] at hsh'; simp [stPoolEmptySegment, upd_same] at hsh'
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss] at hsh' ⊢
              have ⟨hm, hr, ha, ho⟩ := I.seg.owned_props seg' h' hsh'
              by_cases hhh : h' = h
              · rw [hhh] at ha ho ⊢; simp only [upd_same]; exact ⟨hm, hr, ha, ho⟩
              · simp only [upd_other _ _ _ _ hhh]; exact ⟨hm, hr, ha, ho⟩
          heap_segs_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact (I.seg.heap_segs_nodup h).erase seg
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact I.seg.heap_segs_nodup h'
          mem_heap_segs_iff := fun h' seg' => by
            by_cases hhh : h' = h
            · rw [hhh]
              simp only [stPoolEmptySegment, upd_same]
              rw [(I.seg.heap_segs_nodup h).mem_erase_iff]
              by_cases hss : seg' = seg
              · rw [hss]; simp [upd_same]
              · simp only [ne_eq, hss, not_false_eq_true, true_and, upd_other _ _ _ _ hss]
                exact I.seg.mem_heap_segs_iff h seg'
            · by_cases hss : seg' = seg
              · rw [hss]
                simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh, upd_same]
                constructor
                · intro hm; have hsh' := (I.seg.mem_heap_segs_iff h' seg).mp hm
                  rw [hsh] at hsh'; cases hsh'; exact absurd rfl hhh
                · intro h'; cases h'
              · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh, upd_other _ _ _ _ hss]
                exact I.seg.mem_heap_segs_iff h' seg'
          registry_nodup := I.seg.registry_nodup
          mem_registry_iff := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stPoolEmptySegment, upd_same]; exact I.seg.mem_registry_iff seg
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss]; exact I.seg.mem_registry_iff seg'
          registered_iff_mapped := fun seg' => by
            by_cases hss : seg' = seg
            · rw [hss]; simp only [stPoolEmptySegment, upd_same]; exact I.seg.registered_iff_mapped seg
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hss]; exact I.seg.registered_iff_mapped seg' }
      page := pageBlockInv_copy I.page rfl
      busy := remoteBusyInv_copy I.busy rfl rfl
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact I.rem.remote_nodup h
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            have hm' : p ∈ (s.heaps h').remotePages := by
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simpa [stPoolEmptySegment, upd_same] using hm
              · simpa [stPoolEmptySegment, upd_other _ _ _ _ hhh] using hm
            have ⟨ha, hsp, hr⟩ := I.rem.mem_remote_props h' p hm'
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact ⟨ha, hsp, hr⟩
          drainLoop_props := fun t' h' todo hpc => by
            have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
            refine ⟨hnd, fun p hm => ?_⟩
            have ⟨ha, hsp, hr, hnr⟩ := hall p hm
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            refine ⟨ha, by simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact hsp, hr, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnr ⊢; simp only [stPoolEmptySegment, upd_same]; exact hnr
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact hnr
          drainBody_props := fun t' h' p rest hpc => by
            have ⟨hnd, hnp, ha, hsp, hall⟩ := I.rem.drainBody_props t' h' p rest hpc
            have hnep : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha] at this; cases this
            refine ⟨hnd, hnp, ha, by simp only [stPoolEmptySegment, upd_other _ _ _ _ hnep]; exact hsp,
              fun q hq => ?_⟩
            have ⟨haq, hsq, hrq, hnrq⟩ := hall q hq
            have hneq : cfg.segOf q ≠ seg := fun heq => by have := hall_unass q heq; rw [haq] at this; cases this
            refine ⟨haq, by simp only [stPoolEmptySegment, upd_other _ _ _ _ hneq]; exact hsq, hrq, ?_⟩
            by_cases hhh : h' = h
            · rw [hhh] at hnrq ⊢; simp only [stPoolEmptySegment, upd_same]; exact hnrq
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact hnrq
          token_excl := fun t' p htok => by
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
            refine ⟨hr, fun h' => ?_, h2, h3⟩
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stPoolEmptySegment, upd_same]; exact h1 h
            · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact h1 h'
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | h2 | h3
            · left; refine ⟨h', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hm ⊢; simp only [stPoolEmptySegment, upd_same]; exact hm
              · simp only [stPoolEmptySegment, upd_other _ _ _ _ hhh]; exact hm
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3) }
      pc :=
        { tid0_idle := I.pc.tid0_idle, no_null_fault := I.pc.no_null_fault
          fr_props := fun t' p origH hfr => by
            have ⟨ht', hsp, ho', ha'⟩ := I.pc.fr_props t' p origH hfr
            have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [ha'] at this; cases this
            simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact ⟨ht', hsp, ho', ha'⟩
          push_heap_eq := I.pc.push_heap_eq
          owner_pc := fun t' => by
            have hop := I.pc.owner_pc t'
            unfold pcOwnerProp at hop ⊢
            have hpc_eq : (stPoolEmptySegment h seg s).pc t' = s.pc t' := rfl
            rw [hpc_eq]
            cases hpc : s.pc t' with
            | markFullCheck h' p =>
              simp only [hpc] at hop ⊢
              have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [hop.2.1] at this; cases this
              simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact hop
            | reclaimCheck2 h' p fl =>
              simp only [hpc] at hop ⊢
              have hne : cfg.segOf p ≠ seg := fun heq => by have := hall_unass p heq; rw [hop.2.1] at this; cases this
              simp only [stPoolEmptySegment, upd_other _ _ _ _ hne]; exact hop
            | drainLoop h' todo => simp only [hpc] at hop ⊢; exact hop
            | drainCollect h' q rest => simp only [hpc] at hop ⊢; exact hop
            | drainRequeue h' q rest => simp only [hpc] at hop ⊢; exact hop
            | _ => trivial } }

/-- Generic preservation helper for any purge step that only flips `purged := true` on unassigned pages. -/
private theorem inv_of_purge_unassigned {cfg : Config} {s s' : State} (I : Inv cfg s)
    (hsegs : s'.segs = s.segs) (hheaps : s'.heaps = s.heaps) (hth : s'.threadHeap = s.threadHeap)
    (hpc : s'.pc = s.pc) (hab : s'.abandonedHeaps = s.abandonedHeaps)
    (hpool : s'.segmentPool = s.segmentPool) (hreg : s'.registry = s.registry)
    (hpages : ∀ q,
      ((s.pages q).assigned = true → s'.pages q = s.pages q) ∧
      ((s.pages q).assigned = false →
        s'.pages q = s.pages q ∨ s'.pages q = { (s.pages q) with purged := true })) :
    Inv cfg s' := by
  have hfld : ∀ q, (s'.pages q).assigned = (s.pages q).assigned ∧
      (s'.pages q).cap = (s.pages q).cap ∧ (s'.pages q).bump = (s.pages q).bump ∧
      (s'.pages q).used = (s.pages q).used ∧ (s'.pages q).free = (s.pages q).free ∧
      (s'.pages q).threadFree = (s.pages q).threadFree ∧ (s'.pages q).live = (s.pages q).live ∧
      (s'.pages q).preCas = (s.pages q).preCas ∧ (s'.pages q).busyThreads = (s.pages q).busyThreads ∧
      (s'.pages q).remoteBusy = (s.pages q).remoteBusy ∧ (s'.pages q).inFull = (s.pages q).inFull ∧
      (s'.pages q).inRemote = (s.pages q).inRemote ∧ (s'.pages q).inBinQueue = (s.pages q).inBinQueue := by
    intro q
    cases ha : (s.pages q).assigned with
    | true => rw [(hpages q).1 ha]; simp [ha]
    | false =>
      rcases (hpages q).2 ha with he | he <;> rw [he] <;> simp [ha]
  refine
    { heap := heapInv_copy I.heap hheaps hth hab
      seg :=
        { pool_nodup := by rw [hpool]; exact I.seg.pool_nodup
          mem_pool_iff := by rw [hsegs, hpool]; exact I.seg.mem_pool_iff
          unmapped_zero := by rw [hsegs]; exact I.seg.unmapped_zero
          unowned_empty := fun seg hnone => by
            rw [hsegs] at hnone ⊢
            exact ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by rw [(hfld q).1]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := by rw [hsegs, hheaps]; exact I.seg.owned_props
          heap_segs_nodup := by rw [hheaps]; exact I.seg.heap_segs_nodup
          mem_heap_segs_iff := by rw [hsegs, hheaps]; exact I.seg.mem_heap_segs_iff
          registry_nodup := by rw [hreg]; exact I.seg.registry_nodup
          mem_registry_iff := by rw [hsegs, hreg]; exact I.seg.mem_registry_iff
          registered_iff_mapped := by rw [hsegs]; exact I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            rw [(hfld q).1] at hna
            have hu := I.page.unassigned_zero q hna
            simp only [(hfld q).2]; exact hu
          assigned_props := fun q ha => by
            rw [(hfld q).1] at ha
            rw [(hpages q).1 ha]
            exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by rw [(hfld q).2.2.2.2.2.2.2.2.1]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t => by rw [(hfld q).2.2.2.2.2.2.2.2.1, hpc]; exact I.busy.mem_busy_iff q t
          busy_len := fun q => by rw [(hfld q).2.2.2.2.2.2.2.2.2.1, (hfld q).2.2.2.2.2.2.2.2.1]; exact I.busy.busy_len q
          preCas_nodup := fun q => by rw [(hfld q).2.2.2.2.2.2.2.1]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t b => by rw [(hfld q).2.2.2.2.2.2.2.1, hpc]; exact I.busy.mem_preCas_iff q t b }
      rem :=
        { remote_nodup := by rw [hheaps]; exact I.rem.remote_nodup
          mem_remote_props := fun h q hm => by
            rw [hheaps] at hm; rw [hsegs, (hfld q).1, (hfld q).2.2.2.2.2.2.2.2.2.2.2.1]
            exact I.rem.mem_remote_props h q hm
          drainLoop_props := fun t h todo hp => by
            rw [hpc] at hp; have ⟨hnd, hall⟩ := I.rem.drainLoop_props t h todo hp
            refine ⟨hnd, fun q hm => ?_⟩
            rw [hsegs, hheaps, (hfld q).1, (hfld q).2.2.2.2.2.2.2.2.2.2.2.1]; exact hall q hm
          drainBody_props := fun t h q rest hp => by
            rw [hpc] at hp; have ⟨hnd, hnq, ha, hs, hall⟩ := I.rem.drainBody_props t h q rest hp
            refine ⟨hnd, hnq, by rw [(hfld q).1]; exact ha, by rw [hsegs]; exact hs, fun r hr => ?_⟩
            rw [hsegs, hheaps, (hfld r).1, (hfld r).2.2.2.2.2.2.2.2.2.2.2.1]; exact hall r hr
          token_excl := fun t q htok => by
            rw [hpc] at htok; rw [(hfld q).2.2.2.2.2.2.2.2.2.2.2.1, hheaps, hpc]
            exact I.rem.token_excl t q htok
          inRemote_source := fun q hr => by
            rw [(hfld q).2.2.2.2.2.2.2.2.2.2.2.1] at hr; rw [hheaps, hpc]
            exact I.rem.inRemote_source q hr }
      pc :=
        { tid0_idle := by rw [hpc]; exact I.pc.tid0_idle
          no_null_fault := by rw [hpc]; exact I.pc.no_null_fault
          fr_props := fun t q oh hfr => by
            rw [hpc] at hfr; rw [hsegs, (hfld q).1]; exact I.pc.fr_props t q oh hfr
          push_heap_eq := by rw [hpc]; exact I.pc.push_heap_eq
          owner_pc := fun t => by
            have hop := I.pc.owner_pc t
            unfold pcOwnerProp at hop ⊢
            rw [hpc, hth, hsegs]
            cases hp : s.pc t with
            | markFullCheck h q =>
              simp only [hp] at hop ⊢; rw [(hfld q).1, (hfld q).2.2.2.2.2.2.2.2.2.2.1]; exact hop
            | reclaimCheck2 h q fl =>
              simp only [hp] at hop ⊢; rw [(hfld q).1, (hfld q).2.2.2.1, (hfld q).2.2.2.2.2.2.2.2.2.1]; exact hop
            | drainLoop h todo => simp only [hp] at hop ⊢; exact hop
            | drainCollect h q rest => simp only [hp] at hop ⊢; exact hop
            | drainRequeue h q rest => simp only [hp] at hop ⊢; exact hop
            | _ => trivial } }

private theorem inv_purgePage {cfg : Config} {s : State} (I : Inv cfg s)
    {p} (hunassigned : (s.pages p).assigned = false) :
    Inv cfg (stPurgePage p s) :=
  inv_of_purge_unassigned I rfl rfl rfl rfl rfl rfl rfl fun q => by
    by_cases hqp : q = p
    · rw [hqp]; simp [stPurgePage, upd_same, hunassigned]
    · simp [stPurgePage, upd_other _ _ _ _ hqp]

private theorem inv_purgePooledSegment {cfg : Config} {s : State} (I : Inv cfg s)
    {seg} (hpool : seg ∈ s.segmentPool) :
    Inv cfg (stPurgePooledSegment cfg seg s) := by
  have ⟨_, hnone⟩ := (I.seg.mem_pool_iff seg).mp hpool
  have hall_unass := (I.seg.unowned_empty seg hnone).2
  exact inv_of_purge_unassigned I rfl rfl rfl rfl rfl rfl rfl fun q => by
    by_cases hqs : cfg.segOf q = seg
    · simp [stPurgePooledSegment, hqs, hall_unass q hqs]
    · simp [stPurgePooledSegment, hqs]

/-! ### Preservation Lemmas: Group 3 & 4 (Alloc, Local Free, Mark Full, Sweep Requeue) -/

private theorem inv_allocPage {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p bin} (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h)
    (hunassigned : (s.pages p).assigned = false) :
    Inv cfg (stAllocPage cfg p bin s) := by
  have hu := I.page.unassigned_zero p hunassigned
  unfold stAllocPage
  refine inv_of_idle_owner_page_update I hown hidle hseg rfl rfl rfl rfl rfl ?_
  refine ⟨rfl, rfl, Nat.zero_le _, rfl, ?_, ?_, ?_, ?_⟩
  · simp [PageState.carved, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1]
  · intro b; simp [PageState.carved, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1]
  · simp [hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1]
  · simp

private theorem inv_extendFree {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p k} (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h)
    (hass : (s.pages p).assigned = true) (hfree : (s.pages p).free = [])
    (hkle : (s.pages p).bump + k ≤ (s.pages p).cap) :
    Inv cfg (stExtendFree p k s) := by
  have hp := I.page.assigned_props p hass
  unfold stExtendFree
  refine inv_of_idle_owner_page_update I hown hidle hseg hass rfl rfl rfl rfl ?_
  have hmem_old : ∀ b, b ∈ (s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).threadFree ↔
      b < (s.pages p).bump := by
    intro b; have := hp.2.2.2.2.2.1 b; simpa [PageState.carved, hfree] using this
  have hnd_old : ((s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).threadFree).Nodup := by
    have := hp.2.2.2.2.1; simpa [PageState.carved, hfree] using this
  have hperm_new : ({ (s.pages p) with free := List.range' (s.pages p).bump k, bump := (s.pages p).bump + k }).carved.Perm
      (((s.pages p).live ++ (s.pages p).preCas.map Prod.snd ++ (s.pages p).threadFree) ++
       List.range' (s.pages p).bump k) := by
    simp only [PageState.carved]
    have h1 : (List.range' (s.pages p).bump k ++ (s.pages p).threadFree).Perm
        ((s.pages p).threadFree ++ List.range' (s.pages p).bump k) := List.perm_append_comm
    have h2 := h1.append_left ((s.pages p).live ++ (s.pages p).preCas.map Prod.snd)
    simp only [List.append_assoc] at h2 ⊢; exact h2
  refine ⟨hp.1, hp.2.1, hkle, hp.2.2.2.1, ?_, ?_, hp.2.2.2.2.2.2.1, ?_⟩
  · rw [hperm_new.nodup_iff, List.nodup_append]
    refine ⟨hnd_old, List.nodup_range' 1 (by simp), fun a ha b hb => ?_⟩
    have ha' : a < (s.pages p).bump := (hmem_old a).mp ha
    have hb' : (s.pages p).bump ≤ b ∧ b < (s.pages p).bump + k := mem_range'_one.mp hb
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ha' hb'.1)
  · intro b
    change b ∈ ({ (s.pages p) with free := List.range' (s.pages p).bump k, bump := (s.pages p).bump + k } : PageState).carved ↔ b < (s.pages p).bump + k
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
    rw [List.length_range']; have := hp.2.2.2.2.2.2.2; rw [hfree, List.length_nil] at this; omega

private theorem inv_allocFast {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p b bs} (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h)
    (hass : (s.pages p).assigned = true) (hfree : (s.pages p).free = b :: bs) :
    Inv cfg (stAllocFast p b bs s) := by
  have hp := I.page.assigned_props p hass
  unfold stAllocFast
  refine inv_of_idle_owner_page_update I hown hidle hseg hass rfl rfl rfl rfl ?_
  have hperm : ({ (s.pages p) with free := bs, used := (s.pages p).used + 1, live := b :: (s.pages p).live }).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved, hfree]; exact perm_move_head_to_first
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
    hperm.nodup_iff.mpr hp.2.2.2.2.1,
    fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.1 x), ?_, ?_⟩
  · dsimp only; simp only [List.length_cons]; omega
  · dsimp only; have := hp.2.2.2.2.2.2.2; rw [hfree, List.length_cons] at this; omega

private theorem inv_allocSlowCollect {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true) :
    Inv cfg (stCollect p s) := by
  have hc := doCollect_preserves_page I hass
  unfold stCollect
  exact inv_of_idle_owner_page_update I hown hidle hseg hc.1 hc.2.2.2.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
     hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩

private theorem inv_freeLocal {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p b} (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h)
    (hass : (s.pages p).assigned = true) (hlive : b ∈ (s.pages p).live) :
    Inv cfg (stFreeLocal p b s) := by
  have hp := I.page.assigned_props p hass
  unfold stFreeLocal
  refine inv_of_idle_owner_page_update I hown hidle hseg hass rfl rfl rfl rfl ?_
  have hperm : ({ (s.pages p) with free := b :: (s.pages p).free, used := (s.pages p).used - 1, live := (s.pages p).live.erase b, inFull := false, inBinQueue := true } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved]; exact perm_move_first_to_third hlive
  have helen : ((s.pages p).live.erase b).length = (s.pages p).live.length - 1 :=
    List.length_erase_of_mem hlive
  have hpos : 0 < (s.pages p).live.length := List.length_pos_of_mem hlive
  refine ⟨hp.1, hp.2.1, hp.2.2.1, rfl,
    hperm.nodup_iff.mpr hp.2.2.2.2.1,
    fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.1 x), ?_, ?_⟩
  · change (s.pages p).used - 1 = ((s.pages p).live.erase b).length + (s.pages p).preCas.length + (s.pages p).threadFree.length; omega
  · change (s.pages p).used - 1 + (b :: (s.pages p).free).length = (s.pages p).bump; simp only [List.length_cons]; omega

private theorem inv_sweepRequeueFull {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true) :
    Inv cfg (stSweepRequeueFull p s) := by
  have hp := I.page.assigned_props p hass
  unfold stSweepRequeueFull
  exact inv_of_idle_owner_page_update I hown hidle hseg hass rfl rfl rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

private theorem inv_markFullStart {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true) :
    Inv cfg (stMarkFullStart t h p s) := by
  have hp := I.page.assigned_props p hass
  have hI1 := inv_of_idle_owner_page_update I hown hidle hseg hass rfl rfl rfl rfl
    (pg' := { (s.pages p) with inBinQueue := false, inFull := true })
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
  refine
    { heap := heapInv_copy hI1.heap rfl rfl rfl
      seg := segInv_copy hI1.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy hI1.page rfl
      busy :=
        { busy_nodup := hI1.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stMarkFullStart, upd_same, pcInRemoteBusy]
              intro hm; have := (hI1.busy.mem_busy_iff q t).mp hm; simp [hidle, pcInRemoteBusy] at this
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt]; exact hI1.busy.mem_busy_iff q t'
          busy_len := hI1.busy.busy_len
          preCas_nodup := hI1.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp [stMarkFullStart, upd_same, pcPreCas]
              intro hm; have := (hI1.busy.mem_preCas_iff q t b).mp hm; simp [hidle, pcPreCas] at this
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt]; exact hI1.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := hI1.rem.remote_nodup
          mem_remote_props := hI1.rem.mem_remote_props
          drainLoop_props := fun t' h' todo hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; simp [stMarkFullStart, upd_same] at hpc
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt] at hpc
              exact hI1.rem.drainLoop_props t' h' todo hpc
          drainBody_props := fun t' h' q rest hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; rcases hpc with h1 | h1 <;> simp [stMarkFullStart, upd_same] at h1
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt] at hpc
              exact hI1.rem.drainBody_props t' h' q rest hpc
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stMarkFullStart, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := hI1.rem.token_excl t' q htok
              refine ⟨hr, h1, fun t'' h'' => ?_, fun t'' htok'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stMarkFullStart, upd_same, pcDrainTodo]
                · simp only [stMarkFullStart, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at htok''; simp [stMarkFullStart, upd_same, pcHoldsRemoteToken] at htok''
                · simp only [stMarkFullStart, upd_other _ _ _ _ ht2] at htok''; exact h3 t'' htok''
          inRemote_source := fun q hr => by
            rcases hI1.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stMarkFullStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsRemoteToken] at htok
              · simp only [stMarkFullStart, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stMarkFullStart, upd_other _ _ _ _ ht.symm]; exact hI1.pc.tid0_idle
          no_null_fault := fun t' q h' hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; simp [stMarkFullStart, upd_same] at hpc
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt] at hpc
              exact hI1.pc.no_null_fault t' q h' hpc
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stMarkFullStart, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt] at hfr
              exact hI1.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; simp [stMarkFullStart, upd_same] at hpc
            · simp only [stMarkFullStart, upd_other _ _ _ _ htt] at hpc
              exact hI1.pc.push_heap_eq t' q h' oh hpc
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stMarkFullStart, pcOwnerProp, upd_same, hown, hseg, hass]
            · have hop := hI1.pc.owner_pc t'
              simp only [stMarkFullStart, pcOwnerProp, upd_other _ _ _ _ htt] at hop ⊢
              exact hop } }

private theorem inv_markFullCheckEmpty {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hpc : s.pc t = .markFullCheck h p) :
    Inv cfg (stMarkFullCheckEmpty t s) := by
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stMarkFullCheckEmpty, upd_same, pcInRemoteBusy]
              intro hm; have := (I.busy.mem_busy_iff q t).mp hm; simp [hpc, pcInRemoteBusy] at this
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp [stMarkFullCheckEmpty, upd_same, pcPreCas]
              intro hm; have := (I.busy.mem_preCas_iff q t b).mp hm; simp [hpc, pcPreCas] at this
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup, mem_remote_props := I.rem.mem_remote_props
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stMarkFullCheckEmpty, upd_same] at hp'
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt] at hp'
              exact I.rem.drainLoop_props t' h' todo hp'
          drainBody_props := fun t' h' q rest hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stMarkFullCheckEmpty, upd_same] at h1
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt] at hp'
              exact I.rem.drainBody_props t' h' q rest hp'
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stMarkFullCheckEmpty, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨hr, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stMarkFullCheckEmpty, upd_same, pcDrainTodo]
                · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stMarkFullCheckEmpty, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
              · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by
            by_cases ht0 : 0 = t
            · rw [ht0]; simp [stMarkFullCheckEmpty, upd_same]
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ ht0]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stMarkFullCheckEmpty, upd_same] at hp'
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt] at hp'
              exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stMarkFullCheckEmpty, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt] at hfr
              exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stMarkFullCheckEmpty, upd_same] at hp'
            · simp only [stMarkFullCheckEmpty, upd_other _ _ _ _ htt] at hp'
              exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stMarkFullCheckEmpty, pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              simp only [stMarkFullCheckEmpty, pcOwnerProp, upd_other _ _ _ _ htt] at hop ⊢
              exact hop } }

private theorem inv_markFullCheckRace {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p} (hpc : s.pc t = .markFullCheck h p) :
    Inv cfg (stMarkFullCheckRace t p s) := by
  have hop := I.pc.owner_pc t; simp only [pcOwnerProp, hpc] at hop
  obtain ⟨hown, hass, hseg, _⟩ := hop
  have I1 := inv_markFullCheckEmpty I hpc
  have hp := I1.page.assigned_props p hass
  unfold stMarkFullCheckRace
  exact inv_of_idle_owner_page_update I1 hown (by simp [stMarkFullCheckEmpty, upd_same]) hseg
    hass rfl rfl rfl rfl
    (pg' := { (s.pages p) with inFull := false, inBinQueue := true })
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

/-! ### Preservation Lemmas: Group 5 (`drain_remote_pages`) -/

private theorem inv_drainStart {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h) :
    Inv cfg (stDrainStart t h s) := by
  have ⟨_, halloc, _⟩ := I.heap.threadHeap_props t h hown
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            have ⟨ht', ha', htid'⟩ := I.heap.threadHeap_props t' h' hth
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stDrainStart, upd_same]; exact ⟨ht', ha', htid'⟩
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact ⟨ht', ha', htid'⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stDrainStart, upd_same] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h ha' htid'
            · simp only [stDrainStart, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h' ha' htid'
          unalloc_empty := fun h' hua' => by
            by_cases hhh : h' = h
            · rw [hhh] at hua'; simp [stDrainStart, upd_same, halloc] at hua'
            · simp only [stDrainStart, upd_other _ _ _ _ hhh] at hua' ⊢
              exact I.heap.unalloc_empty h' hua'
          abandoned_nodup := I.heap.abandoned_nodup
          mem_abandoned_iff := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stDrainStart, upd_same]; exact I.heap.mem_abandoned_iff h
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact I.heap.mem_abandoned_iff h' }
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero, unowned_empty := I.seg.unowned_empty
          owned_props := fun seg h' hsh => by
            have ⟨hm, hr, ha, ho⟩ := I.seg.owned_props seg h' hsh
            by_cases hhh : h' = h
            · rw [hhh] at ha ho ⊢; simp only [stDrainStart, upd_same]; exact ⟨hm, hr, ha, ho⟩
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact ⟨hm, hr, ha, ho⟩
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
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainStart, upd_same, pcInRemoteBusy]
              intro hm; have := (I.busy.mem_busy_iff q t).mp hm; simp [hidle, pcInRemoteBusy] at this
            · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainStart, upd_same, pcPreCas]
              intro hm; have := (I.busy.mem_preCas_iff q t b).mp hm; simp [hidle, pcPreCas] at this
            · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp [stDrainStart, upd_same]
            · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' p hm => by
            by_cases hhh : h' = h
            · rw [hhh] at hm; simp [stDrainStart, upd_same] at hm
            · simp only [stDrainStart, upd_other _ _ _ _ hhh] at hm; exact I.rem.mem_remote_props h' p hm
          drainLoop_props := fun t' h' todo hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; simp only [stDrainStart, upd_same, PC.drainLoop.injEq] at hpc
              obtain ⟨rfl, rfl⟩ := hpc
              refine ⟨I.rem.remote_nodup h, fun p hm => ?_⟩
              have ⟨ha, hsp, hr⟩ := I.rem.mem_remote_props h p hm
              exact ⟨ha, hsp, hr, by simp [stDrainStart, upd_same]⟩
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hpc
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' todo hpc
              refine ⟨hnd, fun p hm => ?_⟩
              have ⟨ha, hsp, hr, hnr⟩ := hall p hm
              refine ⟨ha, hsp, hr, ?_⟩
              by_cases hhh : h' = h
              · rw [hhh]; simp [stDrainStart, upd_same]
              · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact hnr
          drainBody_props := fun t' h' q rest hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; rcases hpc with h1 | h1 <;> simp [stDrainStart, upd_same] at h1
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hpc
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q rest hpc
              refine ⟨hnd, hnq, ha, hsq, fun r hr => ?_⟩
              have ⟨ha', hs', hr', hnr'⟩ := hall r hr
              refine ⟨ha', hs', hr', ?_⟩
              by_cases hhh : h' = h
              · rw [hhh]; simp [stDrainStart, upd_same]
              · simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact hnr'
          token_excl := fun t' p htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stDrainStart, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' p htok
              refine ⟨hr, fun h' => ?_, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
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
                · rw [ht2] at ht''; simp [stDrainStart, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stDrainStart, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun p hr => by
            rcases I.rem.inRemote_source p hr with ⟨h', hm⟩ | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · by_cases hhh : h' = h
              · rw [hhh] at hm; right; left; exact ⟨t, h, by simp [stDrainStart, upd_same, pcDrainTodo, hm]⟩
              · left; exact ⟨h', by simp only [stDrainStart, upd_other _ _ _ _ hhh]; exact hm⟩
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsRemoteToken] at htok
              · simp only [stDrainStart, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stDrainStart, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' p h' hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; simp [stDrainStart, upd_same] at hpc
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hpc
              exact I.pc.no_null_fault t' p h' hpc
          fr_props := fun t' p oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stDrainStart, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hfr
              exact I.pc.fr_props t' p oh hfr
          push_heap_eq := fun t' p h' oh hpc => by
            by_cases htt : t' = t
            · rw [htt] at hpc; simp [stDrainStart, upd_same] at hpc
            · simp only [stDrainStart, upd_other _ _ _ _ htt] at hpc
              exact I.pc.push_heap_eq t' p h' oh hpc
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainStart, pcOwnerProp, upd_same, hown]
            · have hop := I.pc.owner_pc t'
              simp only [stDrainStart, pcOwnerProp, upd_other _ _ _ _ htt] at hop ⊢; exact hop } }

private theorem inv_drainPopClearRemote {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p rest} (hpc : s.pc t = .drainLoop h (p :: rest)) :
    Inv cfg (stDrainPopClearRemote t h p rest s) := by
  have hown : s.threadHeap t = some h := by
    have hop := I.pc.owner_pc t; simp only [pcOwnerProp, hpc] at hop; exact hop
  have ⟨ht, _, _⟩ := I.heap.threadHeap_props t h hown
  have ⟨hnd_pr, hall⟩ := I.rem.drainLoop_props t h (p :: rest) hpc
  have ⟨hp_nrest, hnd_rest⟩ := List.nodup_cons.mp hnd_pr
  have ⟨hp_ass, hp_seg, hp_rem, hp_nrem⟩ := hall p (List.mem_cons_self ..)
  have hp_not_any_rem : ∀ h', p ∉ (s.heaps h').remotePages := by
    intro h' hm
    have ⟨_, hsp', _⟩ := I.rem.mem_remote_props h' p hm
    rw [hp_seg] at hsp'; cases hsp'; exact hp_nrem hm
  have hp_not_tok : ∀ t', ¬pcHoldsRemoteToken (s.pc t') p := by
    intro t' htok
    have ⟨_, _, hnt, _⟩ := I.rem.token_excl t' p htok
    exact hnt t h (by simp [pcDrainTodo, hpc])
  have hp_not_other_drain : ∀ t' h', t' ≠ t → p ∉ pcDrainTodo (s.pc t') h' := by
    intro t' h' hne hm
    cases hp' : s.pc t' with
    | drainLoop h1 todo =>
      simp only [pcDrainTodo, hp'] at hm
      by_cases heq : h1 = h'
      · subst heq; simp only [↓reduceIte] at hm
        have ⟨_, hall'⟩ := I.rem.drainLoop_props t' h1 todo hp'
        have ⟨_, hsp', _, _⟩ := hall' p hm; rw [hp_seg] at hsp'; cases hsp'
        have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
        exact hne (owner_unique I hop hown)
      · simp only [heq, ↓reduceIte] at hm; cases hm
    | drainCollect h1 q r =>
      simp only [pcDrainTodo, hp'] at hm
      by_cases heq : h1 = h'
      · subst heq; simp only [↓reduceIte] at hm
        have ⟨_, _, _, _, hall'⟩ := I.rem.drainBody_props t' h1 q r (Or.inl hp')
        have ⟨_, hsp', _, _⟩ := hall' p hm; rw [hp_seg] at hsp'; cases hsp'
        have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
        exact hne (owner_unique I hop hown)
      · simp only [heq, ↓reduceIte] at hm; cases hm
    | drainRequeue h1 q r =>
      simp only [pcDrainTodo, hp'] at hm
      by_cases heq : h1 = h'
      · subst heq; simp only [↓reduceIte] at hm
        have ⟨_, _, _, _, hall'⟩ := I.rem.drainBody_props t' h1 q r (Or.inr hp')
        have ⟨_, hsp', _, _⟩ := hall' p hm; rw [hp_seg] at hsp'; cases hsp'
        have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
        exact hne (owner_unique I hop hown)
      · simp only [heq, ↓reduceIte] at hm; cases hm
    | _ => simp [pcDrainTodo, hp'] at hm
  have hno_other_pc : ∀ t', t' ≠ t →
      (∀ h' q, s.pc t' = .markFullCheck h' q → q ≠ p) ∧
      (∀ h' q fl, s.pc t' = .reclaimCheck2 h' q fl → q ≠ p) ∧
      (∀ h' q r, (s.pc t' = .drainCollect h' q r ∨ s.pc t' = .drainRequeue h' q r) → q ≠ p) := by
    intro t' hne
    refine ⟨?_, ?_, ?_⟩
    · intro h' q hp' heq; subst heq
      have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
      rw [hp_seg] at hop; cases hop.2.2.1; exact hne (owner_unique I hop.1 hown)
    · intro h' q fl hp' heq; subst heq
      have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
      rw [hp_seg] at hop; cases hop.2.2.1; exact hne (owner_unique I hop.1 hown)
    · intro h' q r hp' heq; subst heq
      have ⟨_, _, _, hsq, _⟩ := I.rem.drainBody_props t' h' q r hp'
      rw [hp_seg] at hsq; cases hsq
      rcases hp' with h1 | h1
      · have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop
        exact hne (owner_unique I hop hown)
      · have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop
        exact hne (owner_unique I hop hown)
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stDrainPopClearRemote] at hnone; rw [hqp] at hq; rw [hq] at hp_seg; rw [hnone] at hp_seg; cases hp_seg
              · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp]
                exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stDrainPopClearRemote, upd_same, hp_ass] at hna
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp] at hna ⊢
              exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stDrainPopClearRemote, upd_same]; exact I.page.assigned_props p hp_ass
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp] at ha ⊢
              exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stDrainPopClearRemote, upd_same]; exact I.busy.busy_nodup p
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stDrainPopClearRemote, upd_same, pcInRemoteBusy]
              have hmb := I.busy.mem_busy_iff q t; simp only [hpc, pcInRemoteBusy] at hmb
              by_cases hqp : q = p
              · rw [hqp] at hmb ⊢; simp only [upd_same]; exact hmb
              · simp only [upd_other _ _ _ _ hqp]; exact hmb
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp only [upd_same]; exact I.busy.mem_busy_iff p t'
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stDrainPopClearRemote, upd_same]; exact I.busy.busy_len p
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stDrainPopClearRemote, upd_same]; exact I.busy.preCas_nodup p
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stDrainPopClearRemote, upd_same, pcPreCas]
              have hmp := I.busy.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at hmp
              by_cases hqp : q = p
              · rw [hqp] at hmp ⊢; simp only [upd_same]; exact hmp
              · simp only [upd_other _ _ _ _ hqp]; exact hmp
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp only [upd_same]; exact I.busy.mem_preCas_iff p t' b
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            have hne : q ≠ p := fun heq => hp_not_any_rem h' (heq ▸ hm)
            simp only [stDrainPopClearRemote, upd_other _ _ _ _ hne]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainPopClearRemote, upd_same] at hp'
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall'⟩ := I.rem.drainLoop_props t' h' todo hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => hp_not_other_drain t' h' htt (by simp [pcDrainTodo, hp', heq ▸ hq])
              simp only [stDrainPopClearRemote, upd_other _ _ _ _ hne]; exact hall' q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'
              rcases hp' with h1 | h1
              · simp only [stDrainPopClearRemote, upd_same, PC.drainCollect.injEq] at h1
                obtain ⟨rfl, rfl, rfl⟩ := h1
                refine ⟨hnd_rest, hp_nrest, by simp [stDrainPopClearRemote, upd_same, hp_ass], hp_seg,
                  fun x hx => ?_⟩
                have hne : x ≠ p := fun heq => hp_nrest (heq ▸ hx)
                simp only [stDrainPopClearRemote, upd_other _ _ _ _ hne]
                exact hall x (List.mem_cons_of_mem p hx)
              · simp [stDrainPopClearRemote, upd_same] at h1
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall'⟩ := I.rem.drainBody_props t' h' q r hp'
              have hneq := (hno_other_pc t' htt).2.2 h' q r hp'
              refine ⟨hnd, hnq, by simp only [stDrainPopClearRemote, upd_other _ _ _ _ hneq]; exact ha, hsq,
                fun x hx => ?_⟩
              have hnex : x ≠ p := fun heq => hp_not_other_drain t' h' htt (by
                rcases hp' with h1 | h1 <;> simp [pcDrainTodo, h1, heq ▸ hx])
              simp only [stDrainPopClearRemote, upd_other _ _ _ _ hnex]; exact hall' x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stDrainPopClearRemote, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => hp_not_tok t' (heq ▸ htok)
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨by simp only [stDrainPopClearRemote, upd_other _ _ _ _ hne]; exact hr, h1,
                fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp only [stDrainPopClearRemote, upd_same, pcDrainTodo]
                  split
                  · next heq => subst heq; intro hq; exact h2 t h (by simp [pcDrainTodo, hpc, hq])
                  · simp
                · simp only [stDrainPopClearRemote, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stDrainPopClearRemote, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stDrainPopClearRemote, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            by_cases hqp : q = p
            · rw [hqp] at hr; simp [stDrainPopClearRemote, upd_same] at hr
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp] at hr
              rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
              · exact Or.inl h1
              · right; left; refine ⟨t', h', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at hm ⊢
                  simp only [pcDrainTodo, hpc] at hm
                  split at hm
                  · next heq => subst heq; simp only [stDrainPopClearRemote, upd_same, pcDrainTodo, ↓reduceIte]
                                rcases List.mem_cons.mp hm with rfl | hrest
                                · exact absurd rfl hqp
                                · exact hrest
                  · cases hm
                · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt]; exact hm
              · right; right; refine ⟨t', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
                · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stDrainPopClearRemote, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainPopClearRemote, upd_same] at hp'
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt] at hp'
              exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stDrainPopClearRemote, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp]; simp [stDrainPopClearRemote, upd_same, hp_ass]
              · simp only [stDrainPopClearRemote, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainPopClearRemote, upd_same] at hp'
            · simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt] at hp'
              exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainPopClearRemote, pcOwnerProp, upd_same, hown]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [stDrainPopClearRemote, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                have hne := (hno_other_pc t' htt).1 h' q hp'
                simp only [upd_other _ _ _ _ hne]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                have hne := (hno_other_pc t' htt).2.1 h' q fl hp'
                simp only [upd_other _ _ _ _ hne]; exact hop
              | drainLoop h' todo => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

/-- Generic helper for `drainCollect` and `drainRequeuePush` (updates only `s.pages p` keeping
    `assigned = true`, `inRemote`, `remoteBusy`, `busyThreads`, `preCas`, and updates `s.pc t`
    from `drainCollect h p rest` → `drainRequeue h p rest` or `drainRequeue h p rest` → `drainLoop h rest`). -/
private theorem inv_drain_body_step {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p rest} {pc' : PC} {pg' : PageState}
    (hpc_in : s.pc t = .drainCollect h p rest ∨ s.pc t = .drainRequeue h p rest)
    (hpc_out : pc' = .drainRequeue h p rest ∨ pc' = .drainLoop h rest)
    (hass' : pg'.assigned = true)
    (hrem' : pg'.inRemote = (s.pages p).inRemote)
    (hrb' : pg'.remoteBusy = (s.pages p).remoteBusy)
    (hbt' : pg'.busyThreads = (s.pages p).busyThreads)
    (hpc_l' : pg'.preCas = (s.pages p).preCas)
    (hblk' :
      pg'.purged = false ∧ pg'.cap = cfg.binCap p pg'.bin ∧ pg'.bump ≤ pg'.cap ∧
      pg'.inBinQueue = !pg'.inFull ∧ pg'.carved.Nodup ∧
      (∀ b, b ∈ pg'.carved ↔ b < pg'.bump) ∧
      pg'.used = pg'.live.length + pg'.preCas.length + pg'.threadFree.length ∧
      pg'.used + pg'.free.length = pg'.bump) :
    Inv cfg { s with pages := upd s.pages p pg', pc := upd s.pc t pc' } := by
  have hown : s.threadHeap t = some h := by
    have hop := I.pc.owner_pc t; rcases hpc_in with h1 | h1 <;> simp only [pcOwnerProp, h1] at hop <;> exact hop
  have ⟨ht, _, _⟩ := I.heap.threadHeap_props t h hown
  have ⟨hnd_rest, hp_nrest, hp_ass, hp_seg, hall⟩ := I.rem.drainBody_props t h p rest hpc_in
  have htodo_eq : ∀ h', pcDrainTodo pc' h' = pcDrainTodo (s.pc t) h' := by
    intro h'
    rcases hpc_in with h1 | h1 <;> rcases hpc_out with h2 | h2 <;> simp [pcDrainTodo, h1, h2]
  have hno_other_pc : ∀ t', t' ≠ t →
      (∀ h' q, s.pc t' = .markFullCheck h' q → q ≠ p) ∧
      (∀ h' q fl, s.pc t' = .reclaimCheck2 h' q fl → q ≠ p) ∧
      (∀ h' todo, s.pc t' = .drainLoop h' todo → p ∉ todo) ∧
      (∀ h' q r, (s.pc t' = .drainCollect h' q r ∨ s.pc t' = .drainRequeue h' q r) → q ≠ p ∧ p ∉ r) := by
    intro t' hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h' q hp' heq; subst heq
      have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
      rw [hp_seg] at hop; cases hop.2.2.1; exact hne (owner_unique I hop.1 hown)
    · intro h' q fl hp' heq; subst heq
      have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
      rw [hp_seg] at hop; cases hop.2.2.1; exact hne (owner_unique I hop.1 hown)
    · intro h' todo hp' hmem
      have ⟨_, hall'⟩ := I.rem.drainLoop_props t' h' todo hp'
      have ⟨_, hsp', _, _⟩ := hall' p hmem; rw [hp_seg] at hsp'; cases hsp'
      have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop
      exact hne (owner_unique I hop hown)
    · intro h' q r hp'
      have ⟨_, _, _, hsq, hall'⟩ := I.rem.drainBody_props t' h' q r hp'
      have hne_h : h' ≠ h := by
        intro heq; subst heq
        rcases hp' with h1 | h1
        · have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop; exact hne (owner_unique I hop hown)
        · have hop := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop; exact hne (owner_unique I hop hown)
      exact ⟨fun heq => by subst heq; rw [hp_seg] at hsq; cases hsq; exact hne_h rfl,
             fun hmem => by have ⟨_, hsp', _, _⟩ := hall' p hmem; rw [hp_seg] at hsp'; cases hsp'; exact hne_h rfl⟩
  have hpc'_not_fr : ∀ q, ¬pcInRemoteBusy pc' q ∧ (∀ b, ¬pcPreCas pc' q b) ∧
      ¬pcHoldsRemoteToken pc' q ∧ (∀ oh, ¬pcFreeRemoteOrigHeap pc' q oh) := by
    intro q; rcases hpc_out with rfl | rfl <;> simp [pcInRemoteBusy, pcPreCas, pcHoldsRemoteToken, pcFreeRemoteOrigHeap]
  have hpc_in_not_fr : ∀ q, ¬pcInRemoteBusy (s.pc t) q ∧ (∀ b, ¬pcPreCas (s.pc t) q b) ∧
      ¬pcHoldsRemoteToken (s.pc t) q := by
    intro q; rcases hpc_in with h1 | h1 <;> simp [h1, pcInRemoteBusy, pcPreCas, pcHoldsRemoteToken]
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · rw [hqp] at hq; rw [hq] at hp_seg; rw [hnone] at hp_seg; cases hp_seg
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
            · rw [hqp]; simp only [upd_same]; exact hblk'
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hbt']; exact I.busy.busy_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same]
              have hmb := I.busy.mem_busy_iff q t
              have h1 := (hpc_in_not_fr q).1; have h2 := (hpc'_not_fr q).1
              by_cases hqp : q = p
              · rw [hqp] at hmb h1 h2 ⊢; simp only [upd_same, hbt']; exact ⟨fun hm => absurd (hmb.mp hm) h1, fun hm => absurd hm h2⟩
              · simp only [upd_other _ _ _ _ hqp]; exact ⟨fun hm => absurd (hmb.mp hm) h1, fun hm => absurd hm h2⟩
            · simp only [upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp only [upd_same, hbt']; exact I.busy.mem_busy_iff p t'
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hrb', hbt']; exact I.busy.busy_len p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, hpc_l']; exact I.busy.preCas_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same]
              have hmp := I.busy.mem_preCas_iff q t b
              have h1 := (hpc_in_not_fr q).2.1 b; have h2 := (hpc'_not_fr q).2.1 b
              by_cases hqp : q = p
              · rw [hqp] at hmp h1 h2 ⊢; simp only [upd_same, hpc_l']; exact ⟨fun hm => absurd (hmp.mp hm) h1, fun hm => absurd hm h2⟩
              · simp only [upd_other _ _ _ _ hqp]; exact ⟨fun hm => absurd (hmp.mp hm) h1, fun hm => absurd hm h2⟩
            · simp only [upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp only [upd_same, hpc_l']; exact I.busy.mem_preCas_iff p t' b
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            have ⟨ha, hsq, hr⟩ := I.rem.mem_remote_props h' q hm
            by_cases hqp : q = p
            · rw [hqp] at hsq hr ⊢; simp only [upd_same, hass', hrem']; exact ⟨trivial, hsq, hr⟩
            · simp only [upd_other _ _ _ _ hqp]; exact ⟨ha, hsq, hr⟩
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'
              rcases hpc_out with rfl | rfl
              · cases hp'
              · cases hp'; refine ⟨hnd_rest, fun q hq => ?_⟩
                have hne : q ≠ p := fun heq => hp_nrest (heq ▸ hq)
                simp only [upd_other _ _ _ _ hne]; exact hall q hq
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall'⟩ := I.rem.drainLoop_props t' h' todo hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => (hno_other_pc t' htt).2.2.1 h' todo hp' (heq ▸ hq)
              simp only [upd_other _ _ _ _ hne]; exact hall' q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'
              rcases hpc_out with rfl | rfl
              · rcases hp' with h1 | h1
                · cases h1
                · cases h1; refine ⟨hnd_rest, hp_nrest, by simp [upd_same, hass'], hp_seg, fun x hx => ?_⟩
                  have hne : x ≠ p := fun heq => hp_nrest (heq ▸ hx)
                  simp only [upd_other _ _ _ _ hne]; exact hall x hx
              · rcases hp' with h1 | h1 <;> cases h1
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall'⟩ := I.rem.drainBody_props t' h' q r hp'
              have ⟨hneq, hnr⟩ := (hno_other_pc t' htt).2.2.2 h' q r hp'
              refine ⟨hnd, hnq, by simp only [upd_other _ _ _ _ hneq]; exact ha, hsq, fun x hx => ?_⟩
              have hnex : x ≠ p := fun heq => hnr (heq ▸ hx)
              simp only [upd_other _ _ _ _ hnex]; exact hall' x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp only [upd_same] at htok; exact absurd htok (hpc'_not_fr q).2.2.1
            · simp only [upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hr ⊢; simp only [upd_same, hrem']; exact hr
                · simp only [upd_other _ _ _ _ hqp]; exact hr
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp only [upd_same, htodo_eq]; exact h2 t h''
                · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp only [upd_same] at ht''; exact absurd ht'' (hpc'_not_fr q).2.2.1
                · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            have hr' : (s.pages q).inRemote = true := by
              by_cases hqp : q = p
              · rw [hqp] at hr ⊢; simp only [upd_same, hrem'] at hr; exact hr
              · simp only [upd_other _ _ _ _ hqp] at hr; exact hr
            rcases I.rem.inRemote_source q hr' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm ⊢; simp only [upd_same, htodo_eq]; exact hm
              · simp only [upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; exact absurd htok (hpc_in_not_fr q).2.2
              · simp only [upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'; rcases hpc_out with rfl | rfl <;> cases hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp only [upd_same] at hfr; exact absurd hfr ((hpc'_not_fr q).2.2.2 oh)
            · simp only [upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp]; simp only [upd_same, hass']
              · simp only [upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'; rcases hpc_out with rfl | rfl <;> cases hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; unfold pcOwnerProp; simp only [upd_same]
              rcases hpc_out with rfl | rfl <;> exact hown
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                have hne := (hno_other_pc t' htt).1 h' q hp'
                simp only [upd_other _ _ _ _ hne]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                have hne := (hno_other_pc t' htt).2.1 h' q fl hp'
                simp only [upd_other _ _ _ _ hne]; exact hop
              | drainLoop h' todo => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_drainCollect {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p rest} (hpc : s.pc t = .drainCollect h p rest) :
    Inv cfg (stDrainCollect t h p rest s) := by
  have ⟨_, _, hp_ass, _, _⟩ := I.rem.drainBody_props t h p rest (Or.inl hpc)
  have hc := doCollect_preserves_page I hp_ass
  unfold stDrainCollect
  exact inv_drain_body_step I (Or.inl hpc) (Or.inl rfl) hc.1 hc.2.2.2.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
     hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩

private theorem inv_drainRequeuePush {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p rest} (hpc : s.pc t = .drainRequeue h p rest) :
    Inv cfg (stDrainRequeuePush t h p rest s) := by
  have ⟨_, _, hp_ass, _, _⟩ := I.rem.drainBody_props t h p rest (Or.inr hpc)
  have hp := I.page.assigned_props p hp_ass
  unfold stDrainRequeuePush
  exact inv_drain_body_step I (Or.inr hpc) (Or.inr rfl) hp_ass rfl rfl rfl rfl
    ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

private theorem inv_drainRequeueSkip {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p rest} (hpc : s.pc t = .drainRequeue h p rest) :
    Inv cfg (stDrainRequeueSkip t h rest s) := by
  have ⟨_, _, hp_ass, _, _⟩ := I.rem.drainBody_props t h p rest (Or.inr hpc)
  have hp := I.page.assigned_props p hp_ass
  have h1 := inv_drain_body_step I (Or.inr hpc) (Or.inr rfl) (pg' := s.pages p) hp_ass rfl rfl rfl rfl hp
  have hupd : upd s.pages p (s.pages p) = s.pages := by funext q; by_cases hq : q = p <;> simp [upd, hq]
  simpa [stDrainRequeueSkip, hupd] using h1

private theorem inv_drainDone {cfg : Config} {s : State} (I : Inv cfg s)
    {t h} (hpc : s.pc t = .drainLoop h []) :
    Inv cfg (stDrainDone t s) := by
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainDone, upd_same, pcInRemoteBusy]
              intro hm; have := (I.busy.mem_busy_iff q t).mp hm; simp [hpc, pcInRemoteBusy] at this
            · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainDone, upd_same, pcPreCas]
              intro hm; have := (I.busy.mem_preCas_iff q t b).mp hm; simp [hpc, pcPreCas] at this
            · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup, mem_remote_props := I.rem.mem_remote_props
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainDone, upd_same] at hp'
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'
              exact I.rem.drainLoop_props t' h' todo hp'
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stDrainDone, upd_same] at h1
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'
              exact I.rem.drainBody_props t' h' q r hp'
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stDrainDone, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨hr, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stDrainDone, upd_same, pcDrainTodo]
                · simp only [stDrainDone, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stDrainDone, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stDrainDone, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
              · simp only [stDrainDone, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by
            by_cases ht0 : 0 = t
            · rw [ht0]; simp [stDrainDone, upd_same]
            · simp only [stDrainDone, upd_other _ _ _ _ ht0]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainDone, upd_same] at hp'
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'
              exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stDrainDone, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hfr
              exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stDrainDone, upd_same] at hp'
            · simp only [stDrainDone, upd_other _ _ _ _ htt] at hp'
              exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stDrainDone, pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              simp only [stDrainDone, pcOwnerProp, upd_other _ _ _ _ htt] at hop ⊢; exact hop } }

/-! ### Preservation Lemmas: Group 6 (Two-Step Reclamation in `ProtocolMode.fixed`) -/

private theorem inv_reclaimStart_fixed {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p fromLocal} (ht : t ≠ 0) (hidle : s.pc t = .idle) (hown : s.threadHeap t = some h)
    (hseg : (s.segs (cfg.segOf p)).heap = some h) (hass : (s.pages p).assigned = true)
    (hused : (s.pages p).used = 0) (hbusy : (s.pages p).remoteBusy = 0) :
    Inv cfg (stReclaimStart t h p fromLocal s) := by
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stReclaimStart, upd_same, pcInRemoteBusy]
              intro hm; have := (I.busy.mem_busy_iff q t).mp hm; simp [hidle, pcInRemoteBusy] at this
            · simp only [stReclaimStart, upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp [stReclaimStart, upd_same, pcPreCas]
              intro hm; have := (I.busy.mem_preCas_iff q t b).mp hm; simp [hidle, pcPreCas] at this
            · simp only [stReclaimStart, upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup, mem_remote_props := I.rem.mem_remote_props
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stReclaimStart, upd_same] at hp'
            · simp only [stReclaimStart, upd_other _ _ _ _ htt] at hp'
              exact I.rem.drainLoop_props t' h' todo hp'
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stReclaimStart, upd_same] at h1
            · simp only [stReclaimStart, upd_other _ _ _ _ htt] at hp'
              exact I.rem.drainBody_props t' h' q r hp'
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stReclaimStart, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stReclaimStart, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨hr, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stReclaimStart, upd_same, pcDrainTodo]
                · simp only [stReclaimStart, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stReclaimStart, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stReclaimStart, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stReclaimStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsRemoteToken] at htok
              · simp only [stReclaimStart, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stReclaimStart, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stReclaimStart, upd_same] at hp'
            · simp only [stReclaimStart, upd_other _ _ _ _ htt] at hp'
              exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [stReclaimStart, upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [stReclaimStart, upd_other _ _ _ _ htt] at hfr
              exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stReclaimStart, upd_same] at hp'
            · simp only [stReclaimStart, upd_other _ _ _ _ htt] at hp'
              exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stReclaimStart, pcOwnerProp, upd_same, hown, hass, hseg, hused, hbusy]
            · have hop := I.pc.owner_pc t'
              simp only [stReclaimStart, pcOwnerProp, upd_other _ _ _ _ htt] at hop ⊢; exact hop } }

private theorem inv_reclaimFinishFree_fixed {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p fromLocal} (hpc : s.pc t = .reclaimCheck2 h p fromLocal)
    (hchk2 :
      let pg := if fromLocal then doCollect (s.pages p) else s.pages p
      (pg.used == 0 && !pg.inRemote) = true) :
    Inv cfg (stReclaimFinishFree t p fromLocal s) := by
  have hop := I.pc.owner_pc t; simp only [pcOwnerProp, hpc] at hop
  obtain ⟨hown, hass, hseg, hused, hbusy⟩ := hop
  have hcol : (if fromLocal then doCollect (s.pages p) else s.pages p) = s.pages p := by
    cases fromLocal <;> simp [doCollect_eq_self_of_used_zero I hused]
  rw [hcol] at hchk2
  have hnrem : (s.pages p).inRemote = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk2; exact hchk2.2
  have ⟨hlive0, hpc0, htf0, hbt0, hnpc, hnbusy, hntok, hnfr⟩ := no_fr_when_quiescent I hused hbusy
  have ⟨hnr_rem, hnr_drain, _⟩ := no_remote_when_false I hnrem
  have hst_eq : stReclaimFinishFree t p fromLocal s =
      { s with pages := upd s.pages p (doFreePage (s.pages p)), pc := upd s.pc t .idle } := by
    simp [stReclaimFinishFree, hcol]
  rw [hst_eq]
  have hno_other_pc : ∀ t', t' ≠ t →
      (∀ h' q, s.pc t' = .markFullCheck h' q → q ≠ p) ∧
      (∀ h' q fl, s.pc t' = .reclaimCheck2 h' q fl → q ≠ p) ∧
      (∀ h' todo, s.pc t' = .drainLoop h' todo → p ∉ todo) ∧
      (∀ h' q r, (s.pc t' = .drainCollect h' q r ∨ s.pc t' = .drainRequeue h' q r) → q ≠ p ∧ p ∉ r) := by
    intro t' hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h' q hp' heq; subst heq
      have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop'
      rw [hseg] at hop'; cases hop'.2.2.1; exact hne (owner_unique I hop'.1 hown)
    · intro h' q fl hp' heq; subst heq
      have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop'
      rw [hseg] at hop'; cases hop'.2.2.1; exact hne (owner_unique I hop'.1 hown)
    · intro h' todo hp' hmem
      have ⟨_, hall'⟩ := I.rem.drainLoop_props t' h' todo hp'
      have ⟨_, hsp', _, _⟩ := hall' p hmem; rw [hseg] at hsp'; cases hsp'
      have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, hp'] at hop'
      exact hne (owner_unique I hop' hown)
    · intro h' q r hp'
      have ⟨_, _, _, hsq, hall'⟩ := I.rem.drainBody_props t' h' q r hp'
      have hne_h : h' ≠ h := by
        intro heq; subst heq
        rcases hp' with h1 | h1
        · have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop'; exact hne (owner_unique I hop' hown)
        · have hop' := I.pc.owner_pc t'; simp only [pcOwnerProp, h1] at hop'; exact hne (owner_unique I hop' hown)
      exact ⟨fun heq => by subst heq; rw [hseg] at hsq; cases hsq; exact hne_h rfl,
             fun hmem => by have ⟨_, hsp', _, _⟩ := hall' p hmem; rw [hseg] at hsp'; cases hsp'; exact hne_h rfl⟩
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, doFreePage]
              · simp only [upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp]; simp [upd_same, doFreePage, htf0, hlive0, hpc0, hbt0, hbusy, hnrem]
            · simp only [upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp] at ha; simp [upd_same, doFreePage] at ha
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp [upd_same, doFreePage, hbt0]
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same, pcInRemoteBusy]
              have hmb := I.busy.mem_busy_iff q t; simp only [hpc, pcInRemoteBusy] at hmb
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, doFreePage, hbt0]
              · simp only [upd_other _ _ _ _ hqp]; exact hmb
            · simp only [upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, doFreePage, hbt0, hnbusy t']
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp [upd_same, doFreePage, hbt0, hbusy]
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp [upd_same, doFreePage, hpc0]
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same, pcPreCas]
              have hmp := I.busy.mem_preCas_iff q t b; simp only [hpc, pcPreCas] at hmp
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, doFreePage, hpc0]
              · simp only [upd_other _ _ _ _ hqp]; exact hmp
            · simp only [upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp [upd_same, doFreePage, hpc0, hnpc t' b]
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            have hne : q ≠ p := fun heq => hnr_rem h' (heq ▸ hm)
            simp only [upd_other _ _ _ _ hne]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall'⟩ := I.rem.drainLoop_props t' h' todo hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => (hno_other_pc t' htt).2.2.1 h' todo hp' (heq ▸ hq)
              simp only [upd_other _ _ _ _ hne]; exact hall' q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [upd_same] at h1
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall'⟩ := I.rem.drainBody_props t' h' q r hp'
              have ⟨hneq, hnr⟩ := (hno_other_pc t' htt).2.2.2 h' q r hp'
              refine ⟨hnd, hnq, by simp only [upd_other _ _ _ _ hneq]; exact ha, hsq, fun x hx => ?_⟩
              have hnex : x ≠ p := fun heq => hnr (heq ▸ hx)
              simp only [upd_other _ _ _ _ hnex]; exact hall' x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [upd_same, pcHoldsRemoteToken] at htok
            · simp only [upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => hntok t' (heq ▸ htok)
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨by simp only [upd_other _ _ _ _ hne]; exact hr, h1,
                fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [upd_same, pcDrainTodo]
                · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [upd_same, pcHoldsRemoteToken] at ht''
                · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            by_cases hqp : q = p
            · rw [hqp] at hr; simp [upd_same, doFreePage, hnrem] at hr
            · simp only [upd_other _ _ _ _ hqp] at hr
              rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
              · exact Or.inl h1
              · right; left; refine ⟨t', h', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
                · simp only [upd_other _ _ _ _ htt]; exact hm
              · right; right; refine ⟨t', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
                · simp only [upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by
            by_cases ht0 : 0 = t
            · rw [ht0]; simp [upd_same]
            · simp only [upd_other _ _ _ _ ht0]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              have hne : q ≠ p := by
                intro heq; subst heq; apply hnfr t'
                cases hp' : s.pc t' <;> simp [pcFreeRemoteOrigHeap, pcInFreeRemote, hp'] at hfr ⊢ <;> exact hfr.1
              refine ⟨h1, h2, h3, by simp only [upd_other _ _ _ _ hne]; exact h4⟩
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                have hne := (hno_other_pc t' htt).1 h' q hp'
                simp only [upd_other _ _ _ _ hne]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                have hne := (hno_other_pc t' htt).2.1 h' q fl hp'
                simp only [upd_other _ _ _ _ hne]; exact hop
              | drainLoop h' todo => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_reclaimFinishAbort_fixed {cfg : Config} {s : State} (I : Inv cfg s)
    {t h p fromLocal} (hpc : s.pc t = .reclaimCheck2 h p fromLocal) :
    Inv cfg (stReclaimFinishAbort t p fromLocal s) := by
  have hop := I.pc.owner_pc t; simp only [pcOwnerProp, hpc] at hop
  obtain ⟨_, _, _, hused, _⟩ := hop
  have hcol : (if fromLocal then doCollect (s.pages p) else s.pages p) = s.pages p := by
    cases fromLocal <;> simp [doCollect_eq_self_of_used_zero I hused]
  have hupd : upd s.pages p (s.pages p) = s.pages := by funext q; by_cases hq : q = p <;> simp [upd, hq]
  have hst : stReclaimFinishAbort t p fromLocal s = { s with pc := upd s.pc t .idle } := by
    simp [stReclaimFinishAbort, hcol, hupd]
  rw [hst]
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [upd_same, pcInRemoteBusy]
              intro hm; have := (I.busy.mem_busy_iff q t).mp hm; simp [hpc, pcInRemoteBusy] at this
            · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp [upd_same, pcPreCas]
              intro hm; have := (I.busy.mem_preCas_iff q t b).mp hm; simp [hpc, pcPreCas] at this
            · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup, mem_remote_props := I.rem.mem_remote_props
          drainLoop_props := fun t' h' todo hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.rem.drainLoop_props t' h' todo hp'
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [upd_same] at h1
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.rem.drainBody_props t' h' q r hp'
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [upd_same, pcHoldsRemoteToken] at htok
            · simp only [upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨hr, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [upd_same, pcDrainTodo]
                · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [upd_same, pcHoldsRemoteToken] at ht''
                · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
              · simp only [upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by
            by_cases ht0 : 0 = t
            · rw [ht0]; simp [upd_same]
            · simp only [upd_other _ _ _ _ ht0]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr; simp [upd_same, pcFreeRemoteOrigHeap] at hfr
            · simp only [upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              simp only [pcOwnerProp, upd_other _ _ _ _ htt] at hop ⊢; exact hop } }

/-! ### Preservation Lemmas: Group 7 (`free_remote` — all 11 atomic steps in `ProtocolMode.fixed`) -/

/-- Pure-PC `free_remote` transition helper: discharges `frReadFullTrue`, `frReadFullFalse`,
    `frSwapRemoteLose`, and `frReadHeap` cleanly. -/
private theorem inv_fr_pc_only {cfg : Config} {s : State} (I : Inv cfg s)
    {t : ThreadId} {pc' : PC}
    (ht : t ≠ 0)
    (hbusy_eq : ∀ q, pcInRemoteBusy pc' q ↔ pcInRemoteBusy (s.pc t) q)
    (hpc_eq : ∀ q b, pcPreCas pc' q b ↔ pcPreCas (s.pc t) q b)
    (htok_eq : ∀ q, pcHoldsRemoteToken pc' q ↔ pcHoldsRemoteToken (s.pc t) q)
    (htodo_eq : ∀ h, pcDrainTodo pc' h = pcDrainTodo (s.pc t) h)
    (hfr_imp : ∀ q oh, pcFreeRemoteOrigHeap pc' q oh → pcFreeRemoteOrigHeap (s.pc t) q oh)
    (hno_null : ∀ q h, pc' ≠ .frNullHeapFault q h)
    (hno_drain : (∀ h td, pc' ≠ .drainLoop h td) ∧ (∀ h q r, pc' ≠ .drainCollect h q r) ∧
                 (∀ h q r, pc' ≠ .drainRequeue h q r))
    (hpush : ∀ q h oh, pc' = .frPushRemotePage q h oh → h = oh)
    (hown_pc : pcOwnerProp cfg { s with pc := upd s.pc t pc' } t) :
    Inv cfg { s with pc := upd s.pc t pc' } := by
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg := segInv_copy I.seg rfl rfl rfl rfl rfl
      page := pageBlockInv_copy I.page rfl
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same]; exact (I.busy.mem_busy_iff q t).trans (hbusy_eq q).symm
            · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            by_cases htt : t' = t
            · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff q t b).trans (hpc_eq q b).symm
            · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup, mem_remote_props := I.rem.mem_remote_props
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'; exact absurd hp' (hno_drain.1 h' td)
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.rem.drainLoop_props t' h' td hp'
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'
              rcases hp' with h1 | h1
              · exact absurd h1 (hno_drain.2.1 h' q r)
              · exact absurd h1 (hno_drain.2.2 h' q r)
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.rem.drainBody_props t' h' q r hp'
          token_excl := fun t' q htok => by
            have htok_old : pcHoldsRemoteToken (s.pc t') q := by
              by_cases htt : t' = t
              · rw [htt] at htok ⊢; simp only [upd_same] at htok; exact (htok_eq q).mp htok
              · simp only [upd_other _ _ _ _ htt] at htok; exact htok
            have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok_old
            refine ⟨hr, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
            · by_cases ht2 : t'' = t
              · rw [ht2]; simp only [upd_same, htodo_eq]; exact h2 t h''
              · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
            · by_cases ht2 : t'' = t
              · rw [ht2] at ht'' ⊢; simp only [upd_same] at ht''; exact h3 t ((htok_eq q).mp ht'')
              · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm ⊢; simp only [upd_same, htodo_eq]; exact hm
              · simp only [upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok ⊢; simp only [upd_same]; exact (htok_eq q).mpr htok
              · simp only [upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'; exact hno_null q h' hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [upd_same] at hfr; exact I.pc.fr_props t q oh (hfr_imp q oh hfr)
            · simp only [upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp only [upd_same] at hp'; exact hpush q h' oh hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; exact hown_pc
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [upd_other _ _ _ _ htt]
              exact hop } }

private theorem inv_frStart {cfg : Config} {s : State} (I : Inv cfg s)
    {t p b origH} (ht : t ≠ 0) (hidle : s.pc t = .idle)
    (hseg : (s.segs (cfg.segOf p)).heap = some origH)
    (hnotOwn : (s.segs (cfg.segOf p)).owner ≠ t)
    (hass : (s.pages p).assigned = true) (hlive : b ∈ (s.pages p).live) :
    Inv cfg (stFrStart t p b origH s) := by
  have hp := I.page.assigned_props p hass
  have hnot_pc : (t, b) ∉ (s.pages p).preCas := by
    intro hm; have := (I.busy.mem_preCas_iff p t b).mp hm; simp [hidle, pcPreCas] at this
  have hperm : ({ (s.pages p) with live := (s.pages p).live.erase b, preCas := (t, b) :: (s.pages p).preCas } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved, List.map_cons]; exact perm_move_first_to_second hlive
  have helen : ((s.pages p).live.erase b).length = (s.pages p).live.length - 1 :=
    List.length_erase_of_mem hlive
  have hlpos : 0 < (s.pages p).live.length := List.length_pos_of_mem hlive
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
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
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                hperm.nodup_iff.mpr hp.2.2.2.2.1,
                fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.1 x), ?_, hp.2.2.2.2.2.2.2⟩
              change (s.pages p).used = ((s.pages p).live.erase b).length + ((t, b) :: (s.pages p).preCas).length + (s.pages p).threadFree.length
              simp only [List.length_cons]; omega
            · simp only [stFrStart, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same]; exact I.busy.busy_nodup p
            · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases htt : t' = t
            · rw [htt]; simp only [stFrStart, upd_same, pcInRemoteBusy]
              have hmb := I.busy.mem_busy_iff q t; simp only [hidle, pcInRemoteBusy] at hmb
              by_cases hqp : q = p
              · rw [hqp] at hmb ⊢; simp only [upd_same]; exact hmb
              · simp only [upd_other _ _ _ _ hqp]; exact hmb
            · simp only [stFrStart, upd_other _ _ _ _ htt]
              by_cases hqp : q = p
              · rw [hqp]; simp only [upd_same]; exact I.busy.mem_busy_iff p t'
              · simp only [upd_other _ _ _ _ hqp]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same]; exact I.busy.busy_len p
            · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same]
              exact List.nodup_cons.mpr ⟨hnot_pc, I.busy.preCas_nodup p⟩
            · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrStart, upd_same, List.mem_cons, Prod.mk.injEq]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, true_and]
                have hno : (t, b') ∉ (s.pages p).preCas := fun hm => by
                  have := (I.busy.mem_preCas_iff p t b').mp hm; simp [hidle, pcPreCas] at this
                simp [hno, eq_comm]
              · simp only [upd_other _ _ _ _ htt, htt, false_and, false_or]
                exact I.busy.mem_preCas_iff p t' b'
            · simp only [stFrStart, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas]
                have hno : (t, b') ∉ (s.pages q).preCas := fun hm => by
                  have := (I.busy.mem_preCas_iff q t b').mp hm; simp [hidle, pcPreCas] at this
                simp [hno, Ne.symm hqp]
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b' }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [stFrStart, upd_same]; exact I.rem.mem_remote_props h' p hm
            · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrStart, upd_same] at hp'
            · simp only [stFrStart, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [stFrStart, upd_same]; exact hall p hq
              · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact hall q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stFrStart, upd_same] at h1
            · simp only [stFrStart, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q r hp'
              refine ⟨hnd, hnq, ?_, hsq, fun x hx => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at ha ⊢; simp only [stFrStart, upd_same]; exact ha
                · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact ha
              · by_cases hxp : x = p
                · rw [hxp] at hx ⊢; simp only [stFrStart, upd_same]; exact hall p hx
                · simp only [stFrStart, upd_other _ _ _ _ hxp]; exact hall x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFrStart, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stFrStart, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hr ⊢; simp only [stFrStart, upd_same]; exact hr
                · simp only [stFrStart, upd_other _ _ _ _ hqp]; exact hr
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrStart, upd_same, pcDrainTodo]
                · simp only [stFrStart, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFrStart, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stFrStart, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            have hr' : (s.pages q).inRemote = true := by
              by_cases hqp : q = p
              · rw [hqp] at hr ⊢; simpa [stFrStart, upd_same] using hr
              · simpa [stFrStart, upd_other _ _ _ _ hqp] using hr
            rcases I.rem.inRemote_source q hr' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hidle, pcDrainTodo] at hm
              · simp only [stFrStart, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hidle, pcHoldsRemoteToken] at htok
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
              obtain ⟨rfl, rfl⟩ := hfr
              exact ⟨ht, hseg, hnotOwn, by simp [stFrStart, upd_same, hass]⟩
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
            · rw [htt]; simp [stFrStart, pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [stFrStart, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frIncBusy_fixed {cfg : Config} {s : State} (I : Inv cfg s)
    {t p b origH} (hpc : s.pc t = .frStart p b origH) :
    Inv cfg (stFrIncBusy .fixed t p b origH s) := by
  have ⟨ht, hseg, hnotOwn, hass⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have hp := I.page.assigned_props p hass
  have hmem_pc : (t, b) ∈ (s.pages p).preCas := (I.busy.mem_preCas_iff p t b).mpr (by simp [pcPreCas, hpc])
  have hused_pos : 0 < (s.pages p).used := by
    have := List.length_pos_of_mem hmem_pc; omega
  have hnot_busy : t ∉ (s.pages p).busyThreads := fun hm => by
    have := (I.busy.mem_busy_iff p t).mp hm; simp [hpc, pcInRemoteBusy] at this
  have hst : stFrIncBusy .fixed t p b origH s =
      { s with
        pages := upd s.pages p { (s.pages p) with remoteBusy := (s.pages p).remoteBusy + 1, busyThreads := t :: (s.pages p).busyThreads }
        pc := upd s.pc t (.frPushThreadFree p b origH) } := by
    simp [stFrIncBusy]
  rw [hst]
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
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
            · rw [hqp] at hna; simp [upd_same, hass] at hna
            · simp only [upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact hp
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact List.nodup_cons.mpr ⟨hnot_busy, I.busy.busy_nodup p⟩
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, List.mem_cons]
              by_cases htt : t' = t
              · rw [htt]; simp [upd_same, pcInRemoteBusy]
              · simp only [upd_other _ _ _ _ htt, htt, false_or]; exact I.busy.mem_busy_iff p t'
            · simp only [upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcInRemoteBusy]
                have hno : t ∉ (s.pages q).busyThreads := fun hm => by
                  have := (I.busy.mem_busy_iff q t).mp hm; simp [hpc, pcInRemoteBusy] at this
                simp [hno, Ne.symm hqp]
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same, List.length_cons]; rw [I.busy.busy_len p]
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact I.busy.preCas_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            have hpc_eq : ∀ q' b'', pcPreCas (.frPushThreadFree p b origH) q' b'' ↔ pcPreCas (s.pc t) q' b'' :=
              fun _ _ => by simp [hpc, pcPreCas]
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff p t b').trans (hpc_eq p b').symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff p t' b'
            · simp only [upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff q t b').trans (hpc_eq q b').symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b' }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [upd_same]; exact I.rem.mem_remote_props h' p hm
            · simp only [upd_other _ _ _ _ hqp]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [upd_same]; exact hall p hq
              · simp only [upd_other _ _ _ _ hqp]; exact hall q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [upd_same] at h1
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q r hp'
              refine ⟨hnd, hnq, ?_, hsq, fun x hx => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at ha ⊢; simp only [upd_same]; exact ha
                · simp only [upd_other _ _ _ _ hqp]; exact ha
              · by_cases hxp : x = p
                · rw [hxp] at hx ⊢; simp only [upd_same]; exact hall p hx
                · simp only [upd_other _ _ _ _ hxp]; exact hall x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [upd_same, pcHoldsRemoteToken] at htok
            · simp only [upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hr ⊢; simp only [upd_same]; exact hr
                · simp only [upd_other _ _ _ _ hqp]; exact hr
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [upd_same, pcDrainTodo]
                · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [upd_same, pcHoldsRemoteToken] at ht''
                · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            have hr' : (s.pages q).inRemote = true := by
              by_cases hqp : q = p
              · rw [hqp] at hr ⊢; simpa [upd_same] using hr
              · simpa [upd_other _ _ _ _ hqp] using hr
            rcases I.rem.inRemote_source q hr' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
              · simp only [upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [upd_same, pcFreeRemoteOrigHeap] at hfr
              obtain ⟨rfl, rfl⟩ := hfr; exact ⟨ht, hseg, hnotOwn, by simp [upd_same, hass]⟩
            · simp only [upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [upd_same]; exact h4
              · simp only [upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop; omega
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frPushBlock {cfg : Config} {s : State} (I : Inv cfg s)
    {t p b origH} (hpc : s.pc t = .frPushThreadFree p b origH) :
    Inv cfg (stFrPushBlock t p b origH s) := by
  have ⟨ht, hseg, hnotOwn, hass⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have hp := I.page.assigned_props p hass
  have hmem_pc : (t, b) ∈ (s.pages p).preCas := (I.busy.mem_preCas_iff p t b).mpr (by simp [pcPreCas, hpc])
  have hpc_len : ((s.pages p).preCas.erase (t, b)).length = (s.pages p).preCas.length - 1 :=
    List.length_erase_of_mem hmem_pc
  have hpc_pos : 0 < (s.pages p).preCas.length := List.length_pos_of_mem hmem_pc
  have hperm : ({ (s.pages p) with threadFree := b :: (s.pages p).threadFree, preCas := (s.pages p).preCas.erase (t, b) } : PageState).carved.Perm
      (s.pages p).carved := by
    simp only [PageState.carved]
    exact perm_move_second_to_fourth ((List.perm_cons_erase hmem_pc).map Prod.snd)
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stFrPushBlock] at hnone; rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stFrPushBlock, upd_same, hass] at hna
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrPushBlock, upd_same]
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
                hperm.nodup_iff.mpr hp.2.2.2.2.1,
                fun x => hperm.mem_iff.trans (hp.2.2.2.2.2.1 x), ?_, hp.2.2.2.2.2.2.2⟩
              change (s.pages p).used = (s.pages p).live.length + ((s.pages p).preCas.erase (t, b)).length + (b :: (s.pages p).threadFree).length
              simp only [List.length_cons]; omega
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrPushBlock, upd_same]; exact I.busy.busy_nodup p
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            have hb_eq : ∀ q', pcInRemoteBusy (.frCheckFull p origH) q' ↔ pcInRemoteBusy (s.pc t) q' :=
              fun _ => by simp [hpc, pcInRemoteBusy]
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrPushBlock, upd_same]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_busy_iff p t).trans (hb_eq p).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff p t'
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_busy_iff q t).trans (hb_eq q).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrPushBlock, upd_same]; exact I.busy.busy_len p
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrPushBlock, upd_same]; exact (I.busy.preCas_nodup p).erase (t, b)
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrPushBlock, upd_same]
              rw [(I.busy.preCas_nodup p).mem_erase_iff]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, iff_false, not_and]
                intro hne hm; have := (I.busy.mem_preCas_iff p t b').mp hm
                simp only [hpc, pcPreCas] at this; exact hne (by rw [this.2])
              · simp only [upd_other _ _ _ _ htt, ne_eq, Prod.mk.injEq, htt, false_and, not_false_eq_true, true_and]
                exact I.busy.mem_preCas_iff p t' b'
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcPreCas, iff_false]
                intro hm; have := (I.busy.mem_preCas_iff q t b').mp hm
                simp only [hpc, pcPreCas] at this; exact hqp this.1.symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b' }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [stFrPushBlock, upd_same]; exact I.rem.mem_remote_props h' p hm
            · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushBlock, upd_same] at hp'
            · simp only [stFrPushBlock, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [stFrPushBlock, upd_same]; exact hall p hq
              · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact hall q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stFrPushBlock, upd_same] at h1
            · simp only [stFrPushBlock, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q r hp'
              refine ⟨hnd, hnq, ?_, hsq, fun x hx => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at ha ⊢; simp only [stFrPushBlock, upd_same]; exact ha
                · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact ha
              · by_cases hxp : x = p
                · rw [hxp] at hx ⊢; simp only [stFrPushBlock, upd_same]; exact hall p hx
                · simp only [stFrPushBlock, upd_other _ _ _ _ hxp]; exact hall x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFrPushBlock, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stFrPushBlock, upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hr ⊢; simp only [stFrPushBlock, upd_same]; exact hr
                · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact hr
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrPushBlock, upd_same, pcDrainTodo]
                · simp only [stFrPushBlock, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFrPushBlock, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stFrPushBlock, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            have hr' : (s.pages q).inRemote = true := by
              by_cases hqp : q = p
              · rw [hqp] at hr ⊢; simpa [stFrPushBlock, upd_same] using hr
              · simpa [stFrPushBlock, upd_other _ _ _ _ hqp] using hr
            rcases I.rem.inRemote_source q hr' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [stFrPushBlock, upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
              · simp only [stFrPushBlock, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrPushBlock, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushBlock, upd_same] at hp'
            · simp only [stFrPushBlock, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [stFrPushBlock, upd_same, pcFreeRemoteOrigHeap] at hfr
              obtain ⟨rfl, rfl⟩ := hfr; exact ⟨ht, hseg, hnotOwn, by simp [stFrPushBlock, upd_same, hass]⟩
            · simp only [stFrPushBlock, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stFrPushBlock, upd_same]; exact h4
              · simp only [stFrPushBlock, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushBlock, upd_same] at hp'
            · simp only [stFrPushBlock, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stFrPushBlock, pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [stFrPushBlock, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frSwapRemoteWin {cfg : Config} {s : State} (I : Inv cfg s)
    {t p origH} (hpc : s.pc t = .frSwapRemote p origH) (hnrem : (s.pages p).inRemote = false) :
    Inv cfg (stFrSwapRemoteWin t p origH s) := by
  have ⟨ht, hseg, hnotOwn, hass⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have ⟨hnr_rem, hnr_drain, hnr_tok⟩ := no_remote_when_false I hnrem
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
      seg :=
        { pool_nodup := I.seg.pool_nodup, mem_pool_iff := I.seg.mem_pool_iff
          unmapped_zero := I.seg.unmapped_zero
          unowned_empty := fun seg hnone =>
            ⟨(I.seg.unowned_empty seg hnone).1, fun q hq => by
              by_cases hqp : q = p
              · simp only [stFrSwapRemoteWin] at hnone; rw [hqp] at hq; rw [hq] at hseg; rw [hnone] at hseg; cases hseg
              · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]; exact (I.seg.unowned_empty seg hnone).2 q hq⟩
          owned_props := I.seg.owned_props, heap_segs_nodup := I.seg.heap_segs_nodup
          mem_heap_segs_iff := I.seg.mem_heap_segs_iff, registry_nodup := I.seg.registry_nodup
          mem_registry_iff := I.seg.mem_registry_iff, registered_iff_mapped := I.seg.registered_iff_mapped }
      page :=
        { unassigned_zero := fun q hna => by
            by_cases hqp : q = p
            · rw [hqp] at hna; simp [stFrSwapRemoteWin, upd_same, hass] at hna
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrSwapRemoteWin, upd_same]; exact I.page.assigned_props p hass
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrSwapRemoteWin, upd_same]; exact I.busy.busy_nodup p
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            have hb_eq : ∀ q', pcInRemoteBusy (.frReadHeap p origH) q' ↔ pcInRemoteBusy (s.pc t) q' :=
              fun _ => by simp [hpc, pcInRemoteBusy]
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrSwapRemoteWin, upd_same]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_busy_iff p t).trans (hb_eq p).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff p t'
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_busy_iff q t).trans (hb_eq q).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrSwapRemoteWin, upd_same]; exact I.busy.busy_len p
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrSwapRemoteWin, upd_same]; exact I.busy.preCas_nodup p
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            have hpc_eq : ∀ q' b', pcPreCas (.frReadHeap p origH) q' b' ↔ pcPreCas (s.pc t) q' b' :=
              fun _ _ => by simp [hpc, pcPreCas]
            by_cases hqp : q = p
            · rw [hqp]; simp only [stFrSwapRemoteWin, upd_same]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff p t b).trans (hpc_eq p b).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff p t' b
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff q t b).trans (hpc_eq q b).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            have hne : q ≠ p := fun heq => hnr_rem h' (heq ▸ hm)
            simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hne]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrSwapRemoteWin, upd_same] at hp'
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have hne : q ≠ p := fun heq => hnr_drain t' h' (by simp [pcDrainTodo, hp', heq ▸ hq])
              simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hne]; exact hall q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stFrSwapRemoteWin, upd_same] at h1
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q r hp'
              refine ⟨hnd, hnq, ?_, hsq, fun x hx => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at ha ⊢; simp only [stFrSwapRemoteWin, upd_same]; exact ha
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]; exact ha
              · have hnex : x ≠ p := fun heq => hnr_drain t' h' (by rcases hp' with h1 | h1 <;> simp [pcDrainTodo, h1, heq ▸ hx])
                simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hnex]; exact hall x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok ⊢; simp only [stFrSwapRemoteWin, upd_same, pcHoldsRemoteToken] at htok
              subst htok
              refine ⟨by simp [stFrSwapRemoteWin, upd_same], hnr_rem, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrSwapRemoteWin, upd_same, pcDrainTodo]
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ ht2]; exact hnr_drain t'' h''
              · by_cases ht2 : t'' = t
                · exact ht2
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ ht2] at ht''; exact absurd ht'' (hnr_tok t'')
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => hnr_tok t' (heq ▸ htok)
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨by simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hne]; exact hr, h1,
                fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrSwapRemoteWin, upd_same, pcDrainTodo]
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp only [stFrSwapRemoteWin, upd_same, pcHoldsRemoteToken] at ht''
                  exact absurd ht''.symm hne
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            by_cases hqp : q = p
            · rw [hqp]; right; right; exact ⟨t, by simp [stFrSwapRemoteWin, upd_same, pcHoldsRemoteToken]⟩
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp] at hr
              rcases I.rem.inRemote_source q hr with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
              · exact Or.inl h1
              · right; left; refine ⟨t', h', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt]; exact hm
              · right; right; refine ⟨t', ?_⟩
                by_cases htt : t' = t
                · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
                · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrSwapRemoteWin, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrSwapRemoteWin, upd_same] at hp'
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [stFrSwapRemoteWin, upd_same, pcFreeRemoteOrigHeap] at hfr
              obtain ⟨rfl, rfl⟩ := hfr; exact ⟨ht, hseg, hnotOwn, by simp [stFrSwapRemoteWin, upd_same, hass]⟩
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt] at hfr
              have ⟨h1, h2, h3, h4⟩ := I.pc.fr_props t' q oh hfr
              refine ⟨h1, h2, h3, ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at h4 ⊢; simp only [stFrSwapRemoteWin, upd_same]; exact h4
              · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrSwapRemoteWin, upd_same] at hp'
            · simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stFrSwapRemoteWin, pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [stFrSwapRemoteWin, upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

private theorem inv_frPushRemote {cfg : Config} {s : State} (I : Inv cfg s)
    {t p h origH} (hpc : s.pc t = .frPushRemotePage p h origH) :
    Inv cfg (stFrPushRemote t p h origH s) := by
  have hheq : h = origH := I.pc.push_heap_eq t p h origH hpc
  subst hheq
  have ⟨ht, hseg, hnotOwn, hass⟩ := I.pc.fr_props t p h (by simp [pcFreeRemoteOrigHeap, hpc])
  have ⟨_, _, halloc, _⟩ := I.seg.owned_props (cfg.segOf p) h hseg
  have ⟨hp_rem, hnr_rem, hnr_drain, huniq_tok⟩ := I.rem.token_excl t p (by simp [pcHoldsRemoteToken, hpc])
  refine
    { heap :=
        { threadHeap_props := fun t' h' hth => by
            have ⟨h1, h2, h3⟩ := I.heap.threadHeap_props t' h' hth
            by_cases hhh : h' = h
            · rw [hhh] at h2 h3 ⊢; simp only [stFrPushRemote, upd_same]; exact ⟨h1, h2, h3⟩
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact ⟨h1, h2, h3⟩
          tid_threadHeap := fun h' ha' htid' => by
            by_cases hhh : h' = h
            · rw [hhh] at ha' htid' ⊢; simp only [stFrPushRemote, upd_same] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h ha' htid'
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh] at ha' htid' ⊢
              exact I.heap.tid_threadHeap h' ha' htid'
          unalloc_empty := fun h' hua' => by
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
      busy :=
        { busy_nodup := I.busy.busy_nodup
          mem_busy_iff := fun q t' => by
            have hb_eq : ∀ q', pcInRemoteBusy (.frDecBusy p h) q' ↔ pcInRemoteBusy (s.pc t) q' :=
              fun _ => by simp [hpc, pcInRemoteBusy]
            by_cases htt : t' = t
            · rw [htt]; simp only [stFrPushRemote, upd_same]; exact (I.busy.mem_busy_iff q t).trans (hb_eq q).symm
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := I.busy.busy_len, preCas_nodup := I.busy.preCas_nodup
          mem_preCas_iff := fun q t' b => by
            have hpc_eq : ∀ q' b', pcPreCas (.frDecBusy p h) q' b' ↔ pcPreCas (s.pc t) q' b' :=
              fun _ _ => by simp [hpc, pcPreCas]
            by_cases htt : t' = t
            · rw [htt]; simp only [stFrPushRemote, upd_same]; exact (I.busy.mem_preCas_iff q t b).trans (hpc_eq q b).symm
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := fun h' => by
            by_cases hhh : h' = h
            · rw [hhh]; simp only [stFrPushRemote, upd_same]
              exact List.nodup_cons.mpr ⟨hnr_rem h, I.rem.remote_nodup h⟩
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact I.rem.remote_nodup h'
          mem_remote_props := fun h' q hm => by
            by_cases hhh : h' = h
            · rw [hhh] at hm ⊢; simp only [stFrPushRemote, upd_same, List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact ⟨hass, hseg, hp_rem⟩
              · exact I.rem.mem_remote_props h q hm'
            · simp only [stFrPushRemote, upd_other _ _ _ _ hhh] at hm; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushRemote, upd_same] at hp'
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              have ⟨ha, hsq, hr, hnr⟩ := hall q hq
              refine ⟨ha, hsq, hr, ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hnr ⊢; simp only [stFrPushRemote, upd_same, List.mem_cons, not_or]
                exact ⟨fun heq => hnr_drain t' h (by simp [pcDrainTodo, hp', hhh, heq ▸ hq]), hnr⟩
              · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact hnr
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [stFrPushRemote, upd_same] at h1
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q r hp'
              refine ⟨hnd, hnq, ha, hsq, fun x hx => ?_⟩
              have ⟨hax, hsx, hrx, hnrx⟩ := hall x hx
              refine ⟨hax, hsx, hrx, ?_⟩
              by_cases hhh : h' = h
              · rw [hhh] at hnrx ⊢; simp only [stFrPushRemote, upd_same, List.mem_cons, not_or]
                exact ⟨fun heq => hnr_drain t' h (by rcases hp' with h1 | h1 <;> simp [pcDrainTodo, h1, hhh, heq ▸ hx]), hnrx⟩
              · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact hnrx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [stFrPushRemote, upd_same, pcHoldsRemoteToken] at htok
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at htok
              have hne : q ≠ p := fun heq => htt (huniq_tok t' (heq ▸ htok))
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨hr, fun h' => ?_, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hhh : h' = h
                · rw [hhh]; simp only [stFrPushRemote, upd_same, List.mem_cons, not_or]; exact ⟨hne, h1 h⟩
                · simp only [stFrPushRemote, upd_other _ _ _ _ hhh]; exact h1 h'
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [stFrPushRemote, upd_same, pcDrainTodo]
                · simp only [stFrPushRemote, upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [stFrPushRemote, upd_same, pcHoldsRemoteToken] at ht''
                · simp only [stFrPushRemote, upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            by_cases hqp : q = p
            · rw [hqp]; left; exact ⟨h, by simp [stFrPushRemote, upd_same]⟩
            · rcases I.rem.inRemote_source q hr with ⟨h', hm⟩ | ⟨t', h', hm⟩ | ⟨t', htok⟩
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
                · rw [htt] at htok; simp only [hpc, pcHoldsRemoteToken] at htok; exact absurd htok.symm hqp
                · simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact htok }
      pc :=
        { tid0_idle := by simp only [stFrPushRemote, upd_other _ _ _ _ ht.symm]; exact I.pc.tid0_idle
          no_null_fault := fun t' q h' hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushRemote, upd_same] at hp'
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'; exact I.pc.no_null_fault t' q h' hp'
          fr_props := fun t' q oh hfr => by
            by_cases htt : t' = t
            · rw [htt] at hfr ⊢; simp only [stFrPushRemote, upd_same, pcFreeRemoteOrigHeap] at hfr
              obtain ⟨rfl, rfl⟩ := hfr; exact ⟨ht, hseg, hnotOwn, hass⟩
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hfr; exact I.pc.fr_props t' q oh hfr
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [stFrPushRemote, upd_same] at hp'
            · simp only [stFrPushRemote, upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [stFrPushRemote, pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [stFrPushRemote, upd_other _ _ _ _ htt]; exact hop } }

private theorem inv_frDecBusy_fixed {cfg : Config} {s : State} (I : Inv cfg s)
    {t p origH} (hpc : s.pc t = .frDecBusy p origH) :
    Inv cfg (stFrDecBusy .fixed t p s) := by
  have ⟨ht, hseg, _, hass⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
  have hp := I.page.assigned_props p hass
  have hmem_bt : t ∈ (s.pages p).busyThreads := (I.busy.mem_busy_iff p t).mpr (by simp [pcInRemoteBusy, hpc])
  have hbt_pos : 0 < (s.pages p).remoteBusy := by
    rw [I.busy.busy_len p]; exact List.length_pos_of_mem hmem_bt
  have hst : stFrDecBusy .fixed t p s =
      { s with
        pages := upd s.pages p { (s.pages p) with remoteBusy := (s.pages p).remoteBusy - 1, busyThreads := (s.pages p).busyThreads.erase t }
        pc := upd s.pc t .idle } := by
    simp [stFrDecBusy]
  rw [hst]
  refine
    { heap := heapInv_copy I.heap rfl rfl rfl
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
            · rw [hqp] at hna; simp [upd_same, hass] at hna
            · simp only [upd_other _ _ _ _ hqp] at hna ⊢; exact I.page.unassigned_zero q hna
          assigned_props := fun q ha => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact hp
            · simp only [upd_other _ _ _ _ hqp] at ha ⊢; exact I.page.assigned_props q ha }
      busy :=
        { busy_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact (I.busy.busy_nodup p).erase t
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_nodup q
          mem_busy_iff := fun q t' => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]
              rw [(I.busy.busy_nodup p).mem_erase_iff]
              by_cases htt : t' = t
              · rw [htt]; simp [upd_same, pcInRemoteBusy]
              · simp only [upd_other _ _ _ _ htt, ne_eq, htt, not_false_eq_true, true_and]
                exact I.busy.mem_busy_iff p t'
            · simp only [upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same, pcInRemoteBusy, iff_false]
                intro hm; have := (I.busy.mem_busy_iff q t).mp hm
                simp only [hpc, pcInRemoteBusy] at this; exact hqp this.symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_busy_iff q t'
          busy_len := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]
              rw [List.length_erase_of_mem hmem_bt, I.busy.busy_len p]
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.busy_len q
          preCas_nodup := fun q => by
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]; exact I.busy.preCas_nodup p
            · simp only [upd_other _ _ _ _ hqp]; exact I.busy.preCas_nodup q
          mem_preCas_iff := fun q t' b => by
            have hpc_eq : ∀ q' b', pcPreCas .idle q' b' ↔ pcPreCas (s.pc t) q' b' :=
              fun _ _ => by simp [hpc, pcPreCas]
            by_cases hqp : q = p
            · rw [hqp]; simp only [upd_same]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff p t b).trans (hpc_eq p b).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff p t' b
            · simp only [upd_other _ _ _ _ hqp]
              by_cases htt : t' = t
              · rw [htt]; simp only [upd_same]; exact (I.busy.mem_preCas_iff q t b).trans (hpc_eq q b).symm
              · simp only [upd_other _ _ _ _ htt]; exact I.busy.mem_preCas_iff q t' b }
      rem :=
        { remote_nodup := I.rem.remote_nodup
          mem_remote_props := fun h' q hm => by
            by_cases hqp : q = p
            · rw [hqp] at hm ⊢; simp only [upd_same]; exact I.rem.mem_remote_props h' p hm
            · simp only [upd_other _ _ _ _ hqp]; exact I.rem.mem_remote_props h' q hm
          drainLoop_props := fun t' h' td hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hall⟩ := I.rem.drainLoop_props t' h' td hp'
              refine ⟨hnd, fun q hq => ?_⟩
              by_cases hqp : q = p
              · rw [hqp] at hq ⊢; simp only [upd_same]; exact hall p hq
              · simp only [upd_other _ _ _ _ hqp]; exact hall q hq
          drainBody_props := fun t' h' q r hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; rcases hp' with h1 | h1 <;> simp [upd_same] at h1
            · simp only [upd_other _ _ _ _ htt] at hp'
              have ⟨hnd, hnq, ha, hsq, hall⟩ := I.rem.drainBody_props t' h' q r hp'
              refine ⟨hnd, hnq, ?_, hsq, fun x hx => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at ha ⊢; simp only [upd_same]; exact ha
                · simp only [upd_other _ _ _ _ hqp]; exact ha
              · by_cases hxp : x = p
                · rw [hxp] at hx ⊢; simp only [upd_same]; exact hall p hx
                · simp only [upd_other _ _ _ _ hxp]; exact hall x hx
          token_excl := fun t' q htok => by
            by_cases htt : t' = t
            · rw [htt] at htok; simp [upd_same, pcHoldsRemoteToken] at htok
            · simp only [upd_other _ _ _ _ htt] at htok
              have ⟨hr, h1, h2, h3⟩ := I.rem.token_excl t' q htok
              refine ⟨?_, h1, fun t'' h'' => ?_, fun t'' ht'' => ?_⟩
              · by_cases hqp : q = p
                · rw [hqp] at hr ⊢; simp only [upd_same]; exact hr
                · simp only [upd_other _ _ _ _ hqp]; exact hr
              · by_cases ht2 : t'' = t
                · rw [ht2]; simp [upd_same, pcDrainTodo]
                · simp only [upd_other _ _ _ _ ht2]; exact h2 t'' h''
              · by_cases ht2 : t'' = t
                · rw [ht2] at ht''; simp [upd_same, pcHoldsRemoteToken] at ht''
                · simp only [upd_other _ _ _ _ ht2] at ht''; exact h3 t'' ht''
          inRemote_source := fun q hr => by
            have hr' : (s.pages q).inRemote = true := by
              by_cases hqp : q = p
              · rw [hqp] at hr ⊢; simpa [upd_same] using hr
              · simpa [upd_other _ _ _ _ hqp] using hr
            rcases I.rem.inRemote_source q hr' with h1 | ⟨t', h', hm⟩ | ⟨t', htok⟩
            · exact Or.inl h1
            · right; left; refine ⟨t', h', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at hm; simp [hpc, pcDrainTodo] at hm
              · simp only [upd_other _ _ _ _ htt]; exact hm
            · right; right; refine ⟨t', ?_⟩
              by_cases htt : t' = t
              · rw [htt] at htok; simp [hpc, pcHoldsRemoteToken] at htok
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
              · rw [hqp] at h4 ⊢; simp only [upd_same]; exact h4
              · simp only [upd_other _ _ _ _ hqp]; exact h4
          push_heap_eq := fun t' q h' oh hp' => by
            by_cases htt : t' = t
            · rw [htt] at hp'; simp [upd_same] at hp'
            · simp only [upd_other _ _ _ _ htt] at hp'; exact I.pc.push_heap_eq t' q h' oh hp'
          owner_pc := fun t' => by
            by_cases htt : t' = t
            · rw [htt]; simp [pcOwnerProp, upd_same]
            · have hop := I.pc.owner_pc t'
              unfold pcOwnerProp at hop ⊢
              simp only [upd_other _ _ _ _ htt]
              cases hp' : s.pc t' with
              | markFullCheck h' q =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop ⊢; simp only [upd_same]; exact hop
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | reclaimCheck2 h' q fl =>
                simp only [hp'] at hop ⊢
                by_cases hqp : q = p
                · rw [hqp] at hop; omega
                · simp only [upd_other _ _ _ _ hqp]; exact hop
              | drainLoop h' td => simp only [hp'] at hop ⊢; exact hop
              | drainCollect h' q r => simp only [hp'] at hop ⊢; exact hop
              | drainRequeue h' q r => simp only [hp'] at hop ⊢; exact hop
              | _ => trivial } }

/-! ### Master Inductive Step & Reachability Theorem -/

/-- Every transition of the fixed protocol (`ProtocolMode.fixed`) preserves `Inv cfg`. -/
theorem inv_step {cfg : Config} {s s' : State} (I : Inv cfg s) (hstep : Step cfg .fixed s s') :
    Inv cfg s' := by
  cases hstep with
  | createHeap t h _ ht hidle hnone hunalloc =>
    exact inv_createHeap I ht hidle hnone hunalloc
  | abandonHeap t h _ ht hidle hown =>
    exact inv_abandonHeap I ht hidle hown
  | adoptHeap t h _ ht hidle hnone hab =>
    exact inv_adoptHeap I ht hidle hnone hab
  | allocFreshSegment t h seg _ _ _ hown hunmapped =>
    exact inv_allocFreshSegment I hown hunmapped
  | takeSegmentFromPool t h seg _ _ _ hown hpool =>
    exact inv_takeSegmentFromPool I hown hpool
  | poolEmptySegment _ h seg _ _ _ _ hseg hempty =>
    exact inv_poolEmptySegment I hseg hempty
  | purgePage _ _ p _ _ _ _ _ hunassigned =>
    exact inv_purgePage I hunassigned
  | purgePooledSegment _ seg _ _ _ hpool =>
    exact inv_purgePooledSegment I hpool
  | allocPage t h p bin _ _ hidle hown hseg hunassigned =>
    exact inv_allocPage I hidle hown hseg hunassigned
  | extendFree t h p k _ _ hidle hown hseg hass _ hfree _ hkle =>
    exact inv_extendFree I hidle hown hseg hass hfree hkle
  | allocFast t h p b bs _ _ hidle hown hseg hass _ hfree =>
    exact inv_allocFast I hidle hown hseg hass hfree
  | allocSlowCollect t h p _ _ hidle hown hseg hass =>
    exact inv_allocSlowCollect I hidle hown hseg hass
  | markFullStart t h p _ ht hidle hown hseg hass _ _ _ =>
    exact inv_markFullStart I ht hidle hown hseg hass
  | markFullCheckEmpty t h p _ hpc _ =>
    exact inv_markFullCheckEmpty I hpc
  | markFullCheckRace t h p _ hpc _ =>
    exact inv_markFullCheckRace I hpc
  | freeLocal t h p b _ _ hidle hown hseg _ hass hlive =>
    exact inv_freeLocal I hidle hown hseg hass hlive
  | drainStart t h _ ht hidle hown =>
    exact inv_drainStart I ht hidle hown
  | drainPopClearRemote t h p rest _ hpc =>
    exact inv_drainPopClearRemote I hpc
  | drainCollect t h p rest _ hpc =>
    exact inv_drainCollect I hpc
  | drainRequeuePush t h p rest _ hpc _ _ =>
    exact inv_drainRequeuePush I hpc
  | drainRequeueSkip t h p rest _ hpc _ =>
    exact inv_drainRequeueSkip I hpc
  | drainDone t h _ hpc =>
    exact inv_drainDone I hpc
  | sweepRequeueFull t h p _ _ hidle hown hseg hass _ _ _ =>
    exact inv_sweepRequeueFull I hidle hown hseg hass
  | reclaimNoRemoteBusy _ _ _ _ hmode =>
    cases hmode
  | reclaimStart t h p fromLocal _ _ ht hidle hown hseg hass hused hchk1 =>
    simp only [reduceCtorEq, ↓reduceIte] at hchk1
    exact inv_reclaimStart_fixed I ht hidle hown hseg hass hused hchk1
  | reclaimFinishFree t h p fromLocal _ hpc hchk2 =>
    simp only [reduceCtorEq, ↓reduceIte] at hchk2
    exact inv_reclaimFinishFree_fixed I hpc hchk2
  | reclaimFinishAbort t h p fromLocal _ hpc _ =>
    exact inv_reclaimFinishAbort_fixed I hpc
  | frStart t p b origH _ ht hidle hseg hnotOwn hass hlive =>
    exact inv_frStart I ht hidle hseg hnotOwn hass hlive
  | frIncBusy t p b origH _ hpc =>
    exact inv_frIncBusy_fixed I hpc
  | frPushBlock t p b origH _ hpc =>
    exact inv_frPushBlock I hpc
  | frReadFullTrue t p origH _ hpc _ =>
    have ⟨ht, _, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
    exact inv_fr_pc_only I ht
      (fun _ => by simp [hpc, pcInRemoteBusy]) (fun _ _ => by simp [hpc, pcPreCas])
      (fun _ => by simp [hpc, pcHoldsRemoteToken]) (fun _ => by simp [hpc, pcDrainTodo])
      (fun _ _ hfr => by simpa [hpc, pcFreeRemoteOrigHeap] using hfr)
      (fun _ _ h => by cases h) ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      (fun _ _ _ h => by cases h) (by simp [pcOwnerProp, upd_same])
  | frReadFullFalse t p origH _ hpc _ =>
    have ⟨ht, _, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
    exact inv_fr_pc_only I ht
      (fun _ => by simp [hpc, pcInRemoteBusy]) (fun _ _ => by simp [hpc, pcPreCas])
      (fun _ => by simp [hpc, pcHoldsRemoteToken]) (fun _ => by simp [hpc, pcDrainTodo])
      (fun _ _ hfr => by simpa [hpc, pcFreeRemoteOrigHeap] using hfr)
      (fun _ _ h => by cases h) ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      (fun _ _ _ h => by cases h) (by simp [pcOwnerProp, upd_same])
  | frSwapRemoteWin t p origH _ hpc hnrem =>
    exact inv_frSwapRemoteWin I hpc hnrem
  | frSwapRemoteLose t p origH _ hpc _ =>
    have ⟨ht, _, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
    exact inv_fr_pc_only I ht
      (fun _ => by simp [hpc, pcInRemoteBusy]) (fun _ _ => by simp [hpc, pcPreCas])
      (fun _ => by simp [hpc, pcHoldsRemoteToken]) (fun _ => by simp [hpc, pcDrainTodo])
      (fun _ _ hfr => by simpa [hpc, pcFreeRemoteOrigHeap] using hfr)
      (fun _ _ h => by cases h) ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      (fun _ _ _ h => by cases h) (by simp [pcOwnerProp, upd_same])
  | frReadHeap t p h origH _ hpc hseg =>
    have ⟨ht, hsegOrig, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
    have hheq : h = origH := by rw [hseg] at hsegOrig; cases hsegOrig; rfl
    exact inv_fr_pc_only I ht
      (fun _ => by simp [hpc, pcInRemoteBusy]) (fun _ _ => by simp [hpc, pcPreCas])
      (fun _ => by simp [hpc, pcHoldsRemoteToken]) (fun _ => by simp [hpc, pcDrainTodo])
      (fun _ _ hfr => by simpa [hpc, pcFreeRemoteOrigHeap] using hfr)
      (fun _ _ h => by cases h) ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      (fun _ _ _ heq => by cases heq; exact hheq) (by simp [pcOwnerProp, upd_same])
  | frReadHeapNull t p origH _ hpc hseg =>
    have ⟨_, hsegOrig, _, _⟩ := I.pc.fr_props t p origH (by simp [pcFreeRemoteOrigHeap, hpc])
    rw [hseg] at hsegOrig; cases hsegOrig
  | frPushRemote t p h origH _ hpc =>
    exact inv_frPushRemote I hpc
  | frDecBusy t p origH _ hpc =>
    exact inv_frDecBusy_fixed I hpc

/-- Master reachability invariant: `Inv cfg s` holds for EVERY reachable state of `ProtocolMode.fixed`
    for arbitrary `Config` (arbitrary thread, heap, segment, page, and block counts). -/
theorem inv_reachable {cfg : Config} {s : State} (hr : Reachable cfg .fixed s) : Inv cfg s := by
  induction hr with
  | init => exact inv_init cfg
  | step _ hstep ih => exact inv_step ih hstep

end InductiveInvariant

/-!
## Part 5: Main Safety Theorems (Zero `sorry`, Standard Axioms Only)
-/

section SafetyTheorems

/-- **Theorem 1 (No Page UAF / No Reassignment Under `free_remote` / No Null-Heap Dereference):**
    In every reachable state of the fixed protocol (`!remote_busy` checked before `!in_remote`):
    1. Every thread whose PC is inside `free_remote` referencing page `p` (started on heap `origH`)
       sees `p` still assigned (`(s.pages p).assigned = true`), still belonging to the exact same
       heap `origH` (`(s.segs (cfg.segOf p)).heap = some origH`), and not owned by `t`.
    2. No thread ever reaches `frNullHeapFault` (`(*seg).heap == null` in `free_remote:L954`).
    3. No thread's `drain_remote_pages` ever drains a page belonging to another heap or an
       unassigned page. -/
theorem no_page_uaf {cfg : Config} {s : State} (hr : Reachable cfg .fixed s) :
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
  · have ⟨_, hall⟩ := I.rem.drainLoop_props t h (p :: rest) hpc
    have ⟨ha, hseg, _, _⟩ := hall p (List.mem_cons_self ..)
    exact ⟨ha, hseg⟩

/-- **Theorem 2 (Block Partition / No Double-Alloc / No Lost Blocks):**
    In every reachable state, for every assigned page `p`:
    1. Every block index `b < pg.cap` belongs to **at least one** and **at most one** of the 4
       disjoint sets:
       - `liveOrPreCas`: `pg.live ++ pg.preCas.map Prod.snd` (handed out or entering `free_remote`)
       - `localFree`: `pg.free`
       - `remoteFree`: `pg.threadFree`
       - `unallocated`: `{b | pg.bump ≤ b ∧ b < pg.cap}`
       with zero duplicates in any list and zero out-of-range block indices.
    2. Exact conservation equations:
       - `pg.used = pg.live.length + pg.preCas.length + pg.threadFree.length`
       - `pg.used + pg.free.length = pg.bump`
       - `pg.used + pg.free.length + (pg.cap - pg.bump) = pg.cap`. -/
theorem block_partition_and_conservation {cfg : Config} {s : State}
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
  obtain ⟨_, _, hle, _, hnd, hcov, hused, hbump⟩ := hp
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

/-- **Theorem 3 (Queue, `remote_next` Data-Race Freedom, Bin Queue, Abandon/Adopt & Segment-Pool Safety):**
    In every reachable state of the fixed protocol:
    1. No page appears twice on any heap's `remote_pages` stack (`Nodup`).
    2. No page appears on two distinct heaps' `remote_pages` stacks; every page on `h.remote_pages`
       is assigned, belongs to `h`, and has `inRemote = true`.
    3. Exact 3-way exclusive `inRemote` token ownership: `p.inRemote = true` iff `p` is in one of
       the three mutually exclusive locations (a heap's `remote_pages`, an owner's `drainLoop`
       remainder, or a unique thread holding `frReadHeap`/`frPushRemotePage`) — proving
       `(*pg).remote_next` is accessed by at most one writer and never concurrently with a reader!
    4. Bin queue coherence: `(s.pages p).inBinQueue = ((s.pages p).assigned && !(s.pages p).inFull)`.
    5. Abandon/adopt & segment conservation: `abandonedHeaps`, `segmentPool`, `registry`, and every
       `h.segments` have `Nodup`; every mapped segment is in `registry` AND in **exactly one** of
       `segmentPool` (when `heap = none`, all pages unassigned) or `h.segments` for its unique
       owning heap `h` (`zero leaked segments/pages`)! -/
theorem queue_and_handoff_safety {cfg : Config} {s : State} (hr : Reachable cfg .fixed s) :
    (∀ h, (s.heaps h).remotePages.Nodup) ∧
    (∀ h1 h2 p, p ∈ (s.heaps h1).remotePages → p ∈ (s.heaps h2).remotePages → h1 = h2) ∧
    (∀ h p, p ∈ (s.heaps h).remotePages →
      (s.pages p).assigned = true ∧ (s.segs (cfg.segOf p)).heap = some h ∧ (s.pages p).inRemote = true) ∧
    (∀ t1 t2 p, pcHoldsRemoteToken (s.pc t1) p → pcHoldsRemoteToken (s.pc t2) p → t1 = t2) ∧
    (∀ p, (s.pages p).inRemote = true ↔
      (∃ h, p ∈ (s.heaps h).remotePages) ∨
      (∃ t h, p ∈ pcDrainTodo (s.pc t) h) ∨
      (∃ t, pcHoldsRemoteToken (s.pc t) p)) ∧
    (∀ p, (s.pages p).inBinQueue = ((s.pages p).assigned && !(s.pages p).inFull)) ∧
    (s.abandonedHeaps.Nodup ∧ s.segmentPool.Nodup ∧ s.registry.Nodup) ∧
    (∀ seg, (s.segs seg).mapped = true →
      seg ∈ s.registry ∧
      ((seg ∈ s.segmentPool ∧ ∀ h, seg ∉ (s.heaps h).segments) ∨
       (∃ h, seg ∈ (s.heaps h).segments ∧ seg ∉ s.segmentPool ∧
         ∀ h', seg ∈ (s.heaps h').segments → h' = h))) := by
  have I := inv_reachable hr
  refine ⟨I.rem.remote_nodup, ?_, I.rem.mem_remote_props, ?_, ?_, ?_,
    ⟨I.heap.abandoned_nodup, I.seg.pool_nodup, I.seg.registry_nodup⟩, ?_⟩
  · intro h1 h2 p hm1 hm2
    have ⟨_, hs1, _⟩ := I.rem.mem_remote_props h1 p hm1
    have ⟨_, hs2, _⟩ := I.rem.mem_remote_props h2 p hm2
    rw [hs1] at hs2; cases hs2; rfl
  · intro t1 t2 p h1 h2
    exact ((I.rem.token_excl t1 p h1).2.2.2 t2 h2).symm
  · intro p
    constructor
    · exact I.rem.inRemote_source p
    · rintro (⟨h, hm⟩ | ⟨t, h, hm⟩ | ⟨t, htok⟩)
      · exact (I.rem.mem_remote_props h p hm).2.2
      · cases hpc : s.pc t with
        | drainLoop h1 todo =>
          simp only [pcDrainTodo, hpc] at hm
          by_cases heq : h1 = h
          · subst heq; simp only [↓reduceIte] at hm
            exact ((I.rem.drainLoop_props t h1 todo hpc).2 p hm).2.2.1
          · simp only [heq, ↓reduceIte] at hm; cases hm
        | drainCollect h1 q rest =>
          simp only [pcDrainTodo, hpc] at hm
          by_cases heq : h1 = h
          · subst heq; simp only [↓reduceIte] at hm
            exact ((I.rem.drainBody_props t h1 q rest (Or.inl hpc)).2.2.2.2 p hm).2.2.1
          · simp only [heq, ↓reduceIte] at hm; cases hm
        | drainRequeue h1 q rest =>
          simp only [pcDrainTodo, hpc] at hm
          by_cases heq : h1 = h
          · subst heq; simp only [↓reduceIte] at hm
            exact ((I.rem.drainBody_props t h1 q rest (Or.inr hpc)).2.2.2.2 p hm).2.2.1
          · simp only [heq, ↓reduceIte] at hm; cases hm
        | _ => simp [pcDrainTodo, hpc] at hm
      · exact (I.rem.token_excl t p htok).1
  · intro p
    cases ha : (s.pages p).assigned with
    | false =>
      have hu := I.page.unassigned_zero p ha
      simp [hu.2.2.2.2.2.2.2.2.2.2.2]
    | true =>
      have hp := I.page.assigned_props p ha
      simp [hp.2.2.2.1]
  · intro seg hmap
    refine ⟨(I.seg.mem_registry_iff seg).mpr hmap, ?_⟩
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
    In every reachable state, no purged page is assigned, no purged page holds any live,
    pre-CAS, local-free, or remote-free block, and no thread is inside `free_remote` on a purged page. -/
theorem purge_safety {cfg : Config} {s : State} (hr : Reachable cfg .fixed s)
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

end SafetyTheorems

/-!
## Axiom Verification (`#print axioms`)

Every main theorem must depend ONLY on standard Lean axioms (`propext`, `Quot.sound`, optionally
`Classical.choice`) — zero `sorryAx`, zero custom axioms.
-/

#print axioms binOf_lt_nbins
#print axioms binOf_covers
#print axioms binOf_minimal
#print axioms binSize_binOf_dvd_16
#print axioms rustAlloc_routing_and_alignment
#print axioms segmentOf_blockAddr
#print axioms pageIdxOf_blockAddr
#print axioms blockAddr_aligned
#print axioms blocks_in_page_disjoint
#print axioms pages_in_seg_disjoint
#print axioms bug_without_remote_busy
#print axioms bug_without_remote_busy_uaf
#print axioms bug_in_remote_before_remote_busy_sweep
#print axioms bug_in_remote_before_remote_busy_local
#print axioms no_page_uaf
#print axioms block_partition_and_conservation
#print axioms queue_and_handoff_safety
#print axioms purge_safety

end AllocProtocol
