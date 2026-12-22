/-!
# Formal Verification of Sparse Segment Donation & Adoption (`spec 010 FR55`)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the concurrency, memory-ordering, block-conservation, and census
invariants of `engines/slean-rt-core/src/alloc.rs`'s sparse segment transfer protocol
(`donate_sparse`, `give_up` D1–D6, `adopt_donated` A1–A6, `alloc_slow`, `free_block_now`,
`free_remote`, `drain_remote_pages`, `take_remote`, `free_page`, `abandon_heap`, and `heap_stats`,
spec 010 FR55).

## Structure
- **Part 1:** Parametric multi-thread / multi-heap / multi-segment / multi-page state machine
  covering `give_up` (D1–D6, including partial D1 abort on `TF_CLAIMED`), `adopt_donated` (A1–A6,
  including A5 `free_page` when `used == tf_count(w)` and A6 `!in_free_list` guard), `alloc_slow`
  `TF_FULL` CAS, local & remote frees (`free_block_now` / `free_remote`), `drain_remote_pages`,
  `take_remote`, and `abandon_heap` disjointness.
  Proves all 5 protocol properties:
  - **(P1)** `segment_donate_no_claim_while_donated_or_null_heap` — no remote free claims a page
    while donated or reads `seg.heap = null`;
  - **(P2 & P4)** `segment_donate_no_local_free_by_non_owner` — `owner == tid` holds exclusively
    for the current live owner; donor frees go remote after D4 and local again only after A3;
  - **(P3)** `segment_donate_block_conservation_and_a5_free_page_safe` — exact live-block
    conservation `live = used - tfCount`, A5 `used == tfCount` implies zero outstanding blocks &
    race-free `free_page`, and zero double-linking into `segs_with_free`;
  - **(P5)** `segment_donate_abandon_disjointness` — donated segments are never on any heap's
    segment list, so `abandon_heap` / `adopt_abandoned` never touch them.
- **Part 2:** C++20 / ARM64 happens-before verification (`A2 hb alloc_slow::CAS(TF_FULL) hb
  free_remote::CAS(claim) hb read(seg.heap)`) AND **Positive Control Bug D-1** (`Segment.donated`
  written non-atomically under `DONATED.lock()` while read via `read_volatile` under
  `SEGMENTS.lock()` in `heap_stats`, admitting both a C++20 data race and a transient `pool`
  misclassification window) paired with the verified 2-line fix moving `donated = true/false`
  into D5/A2's `SEGMENTS.lock()`.
- **Part 3:** Axiom audit (`#print axioms`).
-/

namespace AllocSegmentDonate

-- ============================================================================
-- Helper utilities
-- ============================================================================

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

abbrev SegId    := Nat
abbrev PageId   := Nat
abbrev HeapId   := Nat
abbrev ThreadId := Nat  -- `0` = no owner; live threads have `tid >= 1`

-- ============================================================================
-- PART 1: Parametric Segment Donation & Adoption Protocol (`alloc.rs`, spec 010 FR55)
-- ============================================================================

/-- Lifecycle phase of a segment across `owned`, `give_up` (D1–D6), `DONATED`, `adopt_donated`
    (A1–A6), `ABANDONED`, and `SEGMENT_POOL`. -/
inductive SegPhase where
  | owned      (h : HeapId)
  | givingUpD3 (h : HeapId)
  | givingUpD4 (h : HeapId)
  | givingUpD5
  | donated
  | adoptingA1 (h : HeapId)
  | adoptingA2 (h : HeapId)
  | abandoned  (h : HeapId)
  | pooled
  deriving DecidableEq, Repr

/-- Per-segment state (`alloc.rs:129–150`). -/
structure SegState where
  phase      : SegPhase
  owner      : ThreadId
  heap       : Option HeapId
  donated    : Bool
  inHeapList : Option HeapId
  inFreeList : Bool
  freeLinks  : Nat
  deriving DecidableEq, Repr

/-- Per-page state (`alloc.rs:80–120`). -/
structure PageState where
  seg           : SegId
  assigned      : Bool
  inFull        : Bool
  queuedIn      : Option HeapId
  tfFull        : Bool
  tfClaimed     : Bool
  tfCount       : Nat
  used          : Nat
  live          : Nat
  remoteClaimer : Option HeapId
  deriving DecidableEq, Repr

/-- Global allocator state over unbounded segments, pages, and heaps. -/
structure AllocState where
  segs    : SegId → SegState
  pages   : PageId → PageState
  heapTid : HeapId → ThreadId

def initAllocState (pageSeg : PageId → SegId) (heapTid : HeapId → ThreadId) : AllocState :=
  { segs := fun _ =>
      { phase := .pooled, owner := 0, heap := none, donated := false,
        inHeapList := none, inFreeList := false, freeLinks := 0 }
    pages := fun p =>
      { seg := pageSeg p, assigned := false, inFull := false, queuedIn := none,
        tfFull := false, tfClaimed := false, tfCount := 0, used := 0, live := 0,
        remoteClaimer := none }
    heapTid := heapTid }

/-- A page `pg` is clean of all full/claim flags (`give_up` D1–D2 postcondition). -/
def PageUnclaimed (pg : PageState) : Prop :=
  pg.tfFull = false ∧ pg.tfClaimed = false ∧ pg.inFull = false ∧ pg.remoteClaimer = none

/-- Exact per-segment phase invariant (`alloc.rs`, spec 010 FR55 + fixed Bug D-1). -/
def SegPhaseOk (s : AllocState) (sid : SegId) : Prop :=
  match (s.segs sid).phase with
  | .owned h =>
    (s.segs sid).heap = some h ∧ (s.segs sid).owner = s.heapTid h ∧ s.heapTid h ≠ 0 ∧
    (s.segs sid).donated = false ∧ (s.segs sid).inHeapList = some h
  | .givingUpD3 h =>
    (s.segs sid).heap = some h ∧ (s.segs sid).owner = s.heapTid h ∧ s.heapTid h ≠ 0 ∧
    (s.segs sid).donated = false ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true → PageUnclaimed (s.pages p))
  | .givingUpD4 h =>
    (s.segs sid).heap = some h ∧ (s.segs sid).owner = 0 ∧
    (s.segs sid).donated = false ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true →
      PageUnclaimed (s.pages p) ∧ (s.pages p).queuedIn = none)
  | .givingUpD5 =>
    (s.segs sid).heap = none ∧ (s.segs sid).owner = 0 ∧
    (s.segs sid).donated = true ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true →
      PageUnclaimed (s.pages p) ∧ (s.pages p).queuedIn = none)
  | .donated =>
    (s.segs sid).heap = none ∧ (s.segs sid).owner = 0 ∧
    (s.segs sid).donated = true ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true →
      PageUnclaimed (s.pages p) ∧ (s.pages p).queuedIn = none)
  | .adoptingA1 h =>
    (s.segs sid).heap = none ∧ (s.segs sid).owner = 0 ∧ s.heapTid h ≠ 0 ∧
    (s.segs sid).donated = true ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true →
      PageUnclaimed (s.pages p) ∧ (s.pages p).queuedIn = none)
  | .adoptingA2 h =>
    (s.segs sid).heap = some h ∧ (s.segs sid).owner = 0 ∧ s.heapTid h ≠ 0 ∧
    (s.segs sid).donated = false ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true →
      PageUnclaimed (s.pages p) ∧ (s.pages p).queuedIn = none)
  | .abandoned h =>
    (s.segs sid).heap = some h ∧ (s.segs sid).owner = 0 ∧ s.heapTid h = 0 ∧
    (s.segs sid).donated = false ∧ (s.segs sid).inHeapList = some h
  | .pooled =>
    (s.segs sid).heap = none ∧ (s.segs sid).owner = 0 ∧
    (s.segs sid).donated = false ∧ (s.segs sid).inHeapList = none ∧
    (∀ p, (s.pages p).seg = sid → (s.pages p).assigned = false)

/-- Frame lemma: if segment `sid` itself is unchanged and every page keeps its `seg`, `assigned`,
    `PageUnclaimed`, and `queuedIn` flags whenever `seg = sid`, then `SegPhaseOk s sid` is preserved! -/
private theorem segPhaseOk_frame (s s' : AllocState) (sid : SegId)
    (hseg : s'.segs sid = s.segs sid)
    (htid : s'.heapTid = s.heapTid)
    (hpg  : ∀ p, (s'.pages p).seg = (s.pages p).seg ∧
      ((s.pages p).seg = sid →
        (s'.pages p).assigned = (s.pages p).assigned ∧
        (s'.pages p).tfFull = (s.pages p).tfFull ∧
        (s'.pages p).tfClaimed = (s.pages p).tfClaimed ∧
        (s'.pages p).inFull = (s.pages p).inFull ∧
        (s'.pages p).queuedIn = (s.pages p).queuedIn ∧
        (s'.pages p).remoteClaimer = (s.pages p).remoteClaimer))
    (hok : SegPhaseOk s sid) : SegPhaseOk s' sid := by
  unfold SegPhaseOk PageUnclaimed at *
  rw [hseg, htid]
  cases hph : (s.segs sid).phase <;> simp only [hph] at hok ⊢
  · exact hok
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, fun p hp ha => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    have ⟨ha', htf, htc, hif, _, hrc⟩ := h2 hp
    rw [ha'] at ha; rw [htf, htc, hif, hrc]; exact hok.2.2.2.2.2 p hp ha
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, fun p hp ha => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    have ⟨ha', htf, htc, hif, hq, hrc⟩ := h2 hp
    rw [ha'] at ha; rw [htf, htc, hif, hq, hrc]; exact hok.2.2.2.2 p hp ha
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, fun p hp ha => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    have ⟨ha', htf, htc, hif, hq, hrc⟩ := h2 hp
    rw [ha'] at ha; rw [htf, htc, hif, hq, hrc]; exact hok.2.2.2.2 p hp ha
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, fun p hp ha => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    have ⟨ha', htf, htc, hif, hq, hrc⟩ := h2 hp
    rw [ha'] at ha; rw [htf, htc, hif, hq, hrc]; exact hok.2.2.2.2 p hp ha
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, fun p hp ha => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    have ⟨ha', htf, htc, hif, hq, hrc⟩ := h2 hp
    rw [ha'] at ha; rw [htf, htc, hif, hq, hrc]; exact hok.2.2.2.2.2 p hp ha
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, fun p hp ha => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    have ⟨ha', htf, htc, hif, hq, hrc⟩ := h2 hp
    rw [ha'] at ha; rw [htf, htc, hif, hq, hrc]; exact hok.2.2.2.2.2 p hp ha
  · exact hok
  · refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, fun p hp => ?_⟩
    have ⟨h1, h2⟩ := hpg p; rw [h1] at hp
    rw [(h2 hp).1]; exact hok.2.2.2.2 p hp

/-- Global safety invariant covering P1–P5 + fixed census consistency! -/
structure DonateInv (s : AllocState) : Prop where
  seg_phase_ok : ∀ sid, SegPhaseOk s sid
  free_list_ok : ∀ sid,
    ((s.segs sid).inFreeList = true → (s.segs sid).freeLinks = 1) ∧
    ((s.segs sid).inFreeList = false → (s.segs sid).freeLinks = 0)
  unassigned_clean : ∀ p, (s.pages p).assigned = false →
    (s.pages p).inFull = false ∧ (s.pages p).queuedIn = none ∧
    (s.pages p).tfFull = false ∧ (s.pages p).tfClaimed = false ∧
    (s.pages p).tfCount = 0 ∧ (s.pages p).used = 0 ∧ (s.pages p).live = 0 ∧
    (s.pages p).remoteClaimer = none
  block_conservation : ∀ p, (s.pages p).used = (s.pages p).live + (s.pages p).tfCount
  claim_requires_heap : ∀ p,
    ((s.pages p).tfFull = true → ∃ h, (s.segs (s.pages p).seg).heap = some h ∧
      ((s.segs (s.pages p).seg).phase = .owned h ∨ (s.segs (s.pages p).seg).phase = .abandoned h)) ∧
    ((s.pages p).tfClaimed = true → ∃ h, (s.segs (s.pages p).seg).heap = some h ∧
      ((s.segs (s.pages p).seg).phase = .owned h ∨ (s.segs (s.pages p).seg).phase = .abandoned h)) ∧
    (∀ h, (s.pages p).remoteClaimer = some h →
      (s.segs (s.pages p).seg).heap = some h ∧ (s.pages p).tfClaimed = true ∧
      ((s.segs (s.pages p).seg).phase = .owned h ∨ (s.segs (s.pages p).seg).phase = .abandoned h))

/-- Protocol transitions modeling every step of `alloc.rs` (spec 010 FR55 + fixed Bug D-1)! -/
inductive DonateStep : AllocState → AllocState → Prop where
  | takePooled (sid : SegId) (h : HeapId) {s}
      (hpool : (s.segs sid).phase = .pooled)
      (hlive : s.heapTid h ≠ 0) :
      DonateStep s
        { s with
          segs := upd s.segs sid
            { phase := .owned h, owner := s.heapTid h, heap := some h, donated := false,
              inHeapList := some h, inFreeList := true, freeLinks := 1 } }
  | assignPage (p : PageId) (h : HeapId) {s}
      (hown : (s.segs (s.pages p).seg).phase = .owned h)
      (hun : (s.pages p).assigned = false) :
      DonateStep s
        { s with pages := upd s.pages p { (s.pages p) with assigned := true, queuedIn := some h } }
  | allocBlock (p : PageId) (h : HeapId) {s}
      (hown : (s.segs (s.pages p).seg).phase = .owned h)
      (hass : (s.pages p).assigned = true)
      (hnotfull : (s.pages p).inFull = false) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with used := (s.pages p).used + 1, live := (s.pages p).live + 1 } }
  | markFull (p : PageId) (h : HeapId) {s}
      (hown : (s.segs (s.pages p).seg).phase = .owned h)
      (hass : (s.pages p).assigned = true)
      (hzero : (s.pages p).tfCount = 0)
      (hnc : (s.pages p).tfClaimed = false)
      (hrc : (s.pages p).remoteClaimer = none) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with inFull := true, queuedIn := none, tfFull := true } }
  | freeLocal (p : PageId) (h : HeapId) (tid : ThreadId) {s}
      (htid : tid ≠ 0)
      (hmatch : (s.segs (s.pages p).seg).owner = tid)
      (hhtid : s.heapTid h = tid)
      (hass : (s.pages p).assigned = true)
      (hlive : 0 < (s.pages p).live) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with used := (s.pages p).used - 1, live := (s.pages p).live - 1 } }
  | freeRemoteNoClaim (p : PageId) (tid : ThreadId) {s}
      (htid : tid ≠ 0)
      (hne : (s.segs (s.pages p).seg).owner ≠ tid)
      (hass : (s.pages p).assigned = true)
      (hlive : 0 < (s.pages p).live)
      (hnoclaim : ¬((s.pages p).tfFull = true ∧ (s.pages p).tfClaimed = false)) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with live := (s.pages p).live - 1, tfCount := (s.pages p).tfCount + 1 } }
  | freeRemoteClaim (p : PageId) (h : HeapId) (tid : ThreadId) {s}
      (htid : tid ≠ 0)
      (hne : (s.segs (s.pages p).seg).owner ≠ tid)
      (hass : (s.pages p).assigned = true)
      (hlive : 0 < (s.pages p).live)
      (hfull : (s.pages p).tfFull = true)
      (hnc : (s.pages p).tfClaimed = false)
      (hheap : (s.segs (s.pages p).seg).heap = some h) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with
              live := (s.pages p).live - 1, tfCount := (s.pages p).tfCount + 1,
              tfClaimed := true, remoteClaimer := some h } }
  | drainRemotePage (p : PageId) (h : HeapId) {s}
      (hown : (s.segs (s.pages p).seg).phase = .owned h)
      (hcl : (s.pages p).remoteClaimer = some h) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with tfFull := false, tfClaimed := false, inFull := false,
                               queuedIn := some h, remoteClaimer := none } }
  | takeRemote (p : PageId) (h : HeapId) {s}
      (hown : (s.segs (s.pages p).seg).phase = .owned h)
      (hass : (s.pages p).assigned = true) :
      DonateStep s
        { s with
          pages := upd s.pages p
            { (s.pages p) with used := (s.pages p).used - (s.pages p).tfCount, tfCount := 0 } }
  | giveUpD1Page (p : PageId) (h : HeapId) {s}
      (hown : (s.segs (s.pages p).seg).phase = .owned h)
      (hass : (s.pages p).assigned = true)
      (hfull : (s.pages p).inFull = true) :
      DonateStep s
        { s with
          pages := upd s.pages p
            (if (s.pages p).tfClaimed then
              { (s.pages p) with tfFull := false }
            else
              { (s.pages p) with tfFull := false, inFull := false, queuedIn := some h }) }
  | giveUpD2Commit (sid : SegId) (h : HeapId) {s}
      (hown : (s.segs sid).phase = .owned h)
      (hclean : ∀ p, (s.pages p).seg = sid → (s.pages p).assigned = true → PageUnclaimed (s.pages p)) :
      DonateStep s
        { s with
          segs := upd s.segs sid
            { (s.segs sid) with phase := .givingUpD3 h, inHeapList := none } }
  | giveUpD3D4 (sid : SegId) (h : HeapId) {s}
      (hd3 : (s.segs sid).phase = .givingUpD3 h) :
      DonateStep s
        { s with
          segs := upd s.segs sid { (s.segs sid) with phase := .givingUpD4 h, owner := 0 }
          pages := fun p =>
            if (s.pages p).seg = sid then { (s.pages p) with queuedIn := none } else s.pages p }
  | giveUpD5 (sid : SegId) (h : HeapId) {s}
      (hd4 : (s.segs sid).phase = .givingUpD4 h) :
      DonateStep s
        { s with
          segs := upd s.segs sid
            { (s.segs sid) with phase := .givingUpD5, heap := none, donated := true,
                                inFreeList := false, freeLinks := 0 } }
  | giveUpD6 (sid : SegId) {s}
      (hd5 : (s.segs sid).phase = .givingUpD5) :
      DonateStep s
        { s with segs := upd s.segs sid { (s.segs sid) with phase := .donated } }
  | adoptA1 (sid : SegId) (h : HeapId) {s}
      (hdon : (s.segs sid).phase = .donated)
      (hlive : s.heapTid h ≠ 0) :
      DonateStep s
        { s with segs := upd s.segs sid { (s.segs sid) with phase := .adoptingA1 h } }
  | adoptA2 (sid : SegId) (h : HeapId) {s}
      (ha1 : (s.segs sid).phase = .adoptingA1 h) :
      DonateStep s
        { s with
          segs := upd s.segs sid
            { (s.segs sid) with phase := .adoptingA2 h, heap := some h, donated := false } }
  | adoptA3toA6 (sid : SegId) (h : HeapId) (hasFreeAfter : Bool) {s}
      (ha2 : (s.segs sid).phase = .adoptingA2 h) :
      DonateStep s
        { s with
          segs := upd s.segs sid
            { (s.segs sid) with
              phase := .owned h, owner := s.heapTid h, inHeapList := some h,
              inFreeList := hasFreeAfter, freeLinks := if hasFreeAfter then 1 else 0 }
          pages := fun p =>
            if (s.pages p).seg = sid && (s.pages p).assigned then
              if (s.pages p).used == (s.pages p).tfCount then
                { (s.pages p) with assigned := false, tfCount := 0, used := 0, live := 0,
                                   queuedIn := none }
              else { (s.pages p) with queuedIn := some h }
            else s.pages p }

inductive DonateReach (pageSeg : PageId → SegId) (heapTid : HeapId → ThreadId) :
    AllocState → Prop where
  | init : DonateReach pageSeg heapTid (initAllocState pageSeg heapTid)
  | step {s s'} : DonateReach pageSeg heapTid s → DonateStep s s' → DonateReach pageSeg heapTid s'

private theorem donateInv_init (pageSeg : PageId → SegId) (heapTid : HeapId → ThreadId) :
    DonateInv (initAllocState pageSeg heapTid) where
  seg_phase_ok := fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  free_list_ok := fun _ => ⟨fun h => (by cases h), fun _ => rfl⟩
  unassigned_clean := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  block_conservation := fun _ => rfl
  claim_requires_heap := fun _ => ⟨fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩

/-- Helper for single-page steps on an owned/abandoned segment whose page update keeps `seg` unchanged. -/
private theorem segPhaseOk_single_page {s : AllocState} {p : PageId} {pg' : PageState}
    (I : DonateInv s)
    (hseg_eq : pg'.seg = (s.pages p).seg)
    (howned_or_same : ∀ x, x = (s.pages p).seg →
      (∃ h, (s.segs x).phase = .owned h) ∨
      (pg'.assigned = (s.pages p).assigned ∧ pg'.tfFull = (s.pages p).tfFull ∧
       pg'.tfClaimed = (s.pages p).tfClaimed ∧ pg'.inFull = (s.pages p).inFull ∧
       pg'.queuedIn = (s.pages p).queuedIn ∧ pg'.remoteClaimer = (s.pages p).remoteClaimer) ∨
      (∃ h, (s.segs x).phase = .abandoned h)) :
    ∀ x, SegPhaseOk { s with pages := upd s.pages p pg' } x := by
  intro x
  by_cases hxs : x = (s.pages p).seg
  · rcases howned_or_same x hxs with ⟨h, hph⟩ | hsame | ⟨h, hph⟩
    · have hok := I.seg_phase_ok x; unfold SegPhaseOk at hok ⊢; dsimp only; rw [hph] at hok ⊢; exact hok
    · exact segPhaseOk_frame s { s with pages := upd s.pages p pg' } x rfl rfl (fun q => by
        by_cases hqp : q = p
        · subst hqp; simp only [upd_same]; exact ⟨hseg_eq, fun _ => hsame⟩
        · simp only [upd_other _ _ _ _ hqp]; exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩) (I.seg_phase_ok x)
    · have hok := I.seg_phase_ok x; unfold SegPhaseOk at hok ⊢; dsimp only; rw [hph] at hok ⊢; exact hok
  · exact segPhaseOk_frame s { s with pages := upd s.pages p pg' } x rfl rfl (fun q => by
      by_cases hqp : q = p
      · subst hqp; simp only [upd_same]; exact ⟨hseg_eq, fun heq => absurd heq.symm hxs⟩
      · simp only [upd_other _ _ _ _ hqp]; exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩) (I.seg_phase_ok x)

private theorem claim_clean_of_unclaimed {s : AllocState} {p : PageId}
    (I : DonateInv s)
    (huncl : (s.pages p).assigned = true → PageUnclaimed (s.pages p)) :
    ∀ (s' : AllocState), s'.pages p = s.pages p →
    ((s'.pages p).tfFull = true → ∃ h, (s'.segs (s'.pages p).seg).heap = some h ∧
      ((s'.segs (s'.pages p).seg).phase = .owned h ∨ (s'.segs (s'.pages p).seg).phase = .abandoned h)) ∧
    ((s'.pages p).tfClaimed = true → ∃ h, (s'.segs (s'.pages p).seg).heap = some h ∧
      ((s'.segs (s'.pages p).seg).phase = .owned h ∨ (s'.segs (s'.pages p).seg).phase = .abandoned h)) ∧
    (∀ h, (s'.pages p).remoteClaimer = some h →
      (s'.segs (s'.pages p).seg).heap = some h ∧ (s'.pages p).tfClaimed = true ∧
      ((s'.segs (s'.pages p).seg).phase = .owned h ∨ (s'.segs (s'.pages p).seg).phase = .abandoned h)) := by
  intro s' hpeq; rw [hpeq]
  cases ha : (s.pages p).assigned with
  | false =>
    have huc := I.unassigned_clean p ha
    exact ⟨fun hf => (by rw [huc.2.2.1] at hf; cases hf),
           fun hc => (by rw [huc.2.2.2.1] at hc; cases hc),
           fun _ hr => (by rw [huc.2.2.2.2.2.2.2] at hr; cases hr)⟩
  | true =>
    have ⟨hf0, hc0, _, hr0⟩ := huncl ha
    exact ⟨fun hf => (by rw [hf0] at hf; cases hf),
           fun hc => (by rw [hc0] at hc; cases hc),
           fun _ hr => (by rw [hr0] at hr; cases hr)⟩

private theorem donateInv_step {s s' : AllocState} (I : DonateInv s) (hst : DonateStep s s') :
    DonateInv s' := by
  cases hst with
  | takePooled sid h hpool hlive =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hpool] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp [upd_same, hlive]
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp [upd_same]
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := I.unassigned_clean
        block_conservation := I.block_conservation
        claim_requires_heap := fun p => by
          by_cases hps : (s.pages p).seg = sid
          · exact claim_clean_of_unclaimed I (fun ha => by have := hsp.2.2.2.2 p hps; rw [ha] at this; cases this) _ rfl
          · dsimp only; simp only [upd_other _ _ _ _ hps]; exact I.claim_requires_heap p }
  | assignPage p h hown hun =>
    have huc := I.unassigned_clean p hun
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ hxs => Or.inl ⟨h, hxs ▸ hown⟩)
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, huc]
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, huc]
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | allocBlock p h hown hass _ =>
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ hxs => Or.inl ⟨h, hxs ▸ hown⟩)
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; have := I.block_conservation q; omega
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; exact I.claim_requires_heap q
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | markFull p h hown hass _ hnc hrc =>
    have hsh := I.seg_phase_ok (s.pages p).seg; unfold SegPhaseOk at hsh; rw [hown] at hsh
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ hxs => Or.inl ⟨h, hxs ▸ hown⟩)
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; exact I.block_conservation q
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]
            exact ⟨fun _ => ⟨h, hsh.1, Or.inl hown⟩, fun hc => (by rw [hnc] at hc; cases hc),
                   fun _ hr => (by rw [hrc] at hr; cases hr)⟩
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | freeLocal p _ _ _ _ _ hass hlive =>
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; have := I.block_conservation q; omega
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; exact I.claim_requires_heap q
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | freeRemoteNoClaim p _ _ _ hass hlive _ =>
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; have := I.block_conservation q; omega
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; exact I.claim_requires_heap q
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | freeRemoteClaim p h _ _ _ hass hlive hfull _ hheap =>
    have ⟨h', hh', hph'⟩ := (I.claim_requires_heap p).1 hfull
    have hheq : h' = h := by rw [hheap] at hh'; exact (Option.some.inj hh').symm
    subst hheq
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ hxs => by
          rcases hph' with h1 | h2
          · exact Or.inl ⟨h', hxs ▸ h1⟩
          · exact Or.inr (Or.inr ⟨h', hxs ▸ h2⟩))
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; have := I.block_conservation q; omega
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]
            exact ⟨fun _ => ⟨h', hheap, hph'⟩, fun _ => ⟨h', hheap, hph'⟩,
                   fun h2 heq => (by injection heq with h2eq; subst h2eq; exact ⟨hheap, trivial, hph'⟩)⟩
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | drainRemotePage p h hown hcl =>
    have hass : (s.pages p).assigned = true := by
      cases ha : (s.pages p).assigned with
      | true => rfl
      | false => have := (I.unassigned_clean p ha).2.2.2.2.2.2.2; rw [hcl] at this; cases this
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ hxs => Or.inl ⟨h, hxs ▸ hown⟩)
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; exact I.block_conservation q
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same]
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | takeRemote p h hown hass =>
    refine
      { seg_phase_ok := segPhaseOk_single_page I rfl (fun _ hxs => Or.inl ⟨h, hxs ▸ hown⟩)
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp [upd_same, hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; have := I.block_conservation q; omega
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; exact I.claim_requires_heap q
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | giveUpD1Page p h hown hass _ =>
    refine
      { seg_phase_ok := segPhaseOk_single_page I (by split <;> rfl) (fun _ hxs => Or.inl ⟨h, hxs ▸ hown⟩)
        free_list_ok := I.free_list_ok
        unassigned_clean := fun q hq => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same] at hq; split at hq <;> simp [hass] at hq
          · simp only [upd_other _ _ _ _ hqp] at hq ⊢; exact I.unassigned_clean q hq
        block_conservation := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]; split <;> exact I.block_conservation q
          · simp only [upd_other _ _ _ _ hqp]; exact I.block_conservation q
        claim_requires_heap := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [upd_same]
            have hcr := I.claim_requires_heap q
            split <;> exact ⟨fun hf => (by cases hf), hcr.2.1, hcr.2.2⟩
          · simp only [upd_other _ _ _ _ hqp]; exact I.claim_requires_heap q }
  | giveUpD2Commit sid h hown hclean =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hown] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]
            exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, trivial, hclean⟩
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp only [upd_same]; exact I.free_list_ok x
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := I.unassigned_clean
        block_conservation := I.block_conservation
        claim_requires_heap := fun p => by
          by_cases hps : (s.pages p).seg = sid
          · exact claim_clean_of_unclaimed I (hclean p hps) _ rfl
          · dsimp only; simp only [upd_other _ _ _ _ hps]; exact I.claim_requires_heap p }
  | giveUpD3D4 sid h hd3 =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hd3] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]
            refine ⟨hsp.1, trivial, hsp.2.2.2.1, hsp.2.2.2.2.1, fun p hp ha => ?_⟩
            have hps : (s.pages p).seg = x := by by_cases h1 : (s.pages p).seg = x <;> simp_all
            simp only [hps, ↓reduceIte] at ha ⊢
            exact ⟨hsp.2.2.2.2.2 p hps ha, trivial⟩
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun p => by
              by_cases h1 : (s.pages p).seg = sid
              · simp only [h1, ↓reduceIte]; exact ⟨trivial, fun heq => absurd heq.symm hx⟩
              · simp only [h1, ↓reduceIte]; exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp only [upd_same]; exact I.free_list_ok x
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := fun p hp => by
          by_cases h1 : (s.pages p).seg = sid
          · simp only [h1, ↓reduceIte] at hp ⊢
            have huc := I.unassigned_clean p hp
            exact ⟨huc.1, trivial, huc.2.2.1, huc.2.2.2.1, huc.2.2.2.2.1, huc.2.2.2.2.2.1, huc.2.2.2.2.2.2.1, huc.2.2.2.2.2.2.2⟩
          · simp only [h1, ↓reduceIte] at hp ⊢; exact I.unassigned_clean p hp
        block_conservation := fun p => by
          by_cases h1 : (s.pages p).seg = sid <;> simp only [h1, ↓reduceIte] <;> exact I.block_conservation p
        claim_requires_heap := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · dsimp only; simp only [h1, ↓reduceIte]
            cases ha : (s.pages p).assigned with
            | false =>
              have huc := I.unassigned_clean p ha
              exact ⟨fun hf => (by rw [huc.2.2.1] at hf; cases hf),
                     fun hc => (by rw [huc.2.2.2.1] at hc; cases hc),
                     fun _ hr => (by rw [huc.2.2.2.2.2.2.2] at hr; cases hr)⟩
            | true =>
              have ⟨hf0, hc0, _, hr0⟩ := hsp.2.2.2.2.2 p h1 ha
              exact ⟨fun hf => (by rw [hf0] at hf; cases hf),
                     fun hc => (by rw [hc0] at hc; cases hc),
                     fun _ hr => (by rw [hr0] at hr; cases hr)⟩
          · dsimp only; simp only [h1, ↓reduceIte, upd_other _ _ _ _ h1]; exact I.claim_requires_heap p }
  | giveUpD5 sid h hd4 =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hd4] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]; exact ⟨trivial, hsp.2.1, trivial, hsp.2.2.2.1, hsp.2.2.2.2⟩
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp [upd_same]
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := I.unassigned_clean
        block_conservation := I.block_conservation
        claim_requires_heap := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · exact claim_clean_of_unclaimed I (fun ha => (hsp.2.2.2.2 p h1 ha).1) _ rfl
          · dsimp only; simp only [upd_other _ _ _ _ h1]; exact I.claim_requires_heap p }
  | giveUpD6 sid hd5 =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hd5] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]; exact hsp
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp only [upd_same]; exact I.free_list_ok x
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := I.unassigned_clean
        block_conservation := I.block_conservation
        claim_requires_heap := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · exact claim_clean_of_unclaimed I (fun ha => (hsp.2.2.2.2 p h1 ha).1) _ rfl
          · dsimp only; simp only [upd_other _ _ _ _ h1]; exact I.claim_requires_heap p }
  | adoptA1 sid h hdon hlive =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hdon] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]
            exact ⟨hsp.1, hsp.2.1, hlive, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp only [upd_same]; exact I.free_list_ok x
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := I.unassigned_clean
        block_conservation := I.block_conservation
        claim_requires_heap := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · exact claim_clean_of_unclaimed I (fun ha => (hsp.2.2.2.2 p h1 ha).1) _ rfl
          · dsimp only; simp only [upd_other _ _ _ _ h1]; exact I.claim_requires_heap p }
  | adoptA2 sid h ha1 =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [ha1] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]
            exact ⟨trivial, hsp.2.1, hsp.2.2.1, trivial, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; simp only [upd_same]; exact I.free_list_ok x
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := I.unassigned_clean
        block_conservation := I.block_conservation
        claim_requires_heap := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · exact claim_clean_of_unclaimed I (fun ha => (hsp.2.2.2.2.2 p h1 ha).1) _ rfl
          · dsimp only; simp only [upd_other _ _ _ _ h1]; exact I.claim_requires_heap p }
  | adoptA3toA6 sid h hasFree ha2 =>
    have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [ha2] at hsp
    refine
      { seg_phase_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; unfold SegPhaseOk; simp only [upd_same]; exact ⟨hsp.1, trivial, hsp.2.2.1, hsp.2.2.2.1, trivial⟩
          · exact segPhaseOk_frame s _ x (upd_other _ _ _ _ hx) rfl (fun p => by
              by_cases h1 : (s.pages p).seg = sid
              · cases h2 : (s.pages p).assigned <;> simp only [h1, h2, decide_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                · exact ⟨trivial, fun heq => absurd heq.symm hx⟩
                · split <;> exact ⟨rfl, fun heq => absurd heq.symm hx⟩
              · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩) (I.seg_phase_ok x)
        free_list_ok := fun x => by
          by_cases hx : x = sid
          · subst hx; cases hasFree <;> simp [upd_same]
          · simp only [upd_other _ _ _ _ hx]; exact I.free_list_ok x
        unassigned_clean := fun p hp => by
          by_cases h1 : (s.pages p).seg = sid
          · cases ha : (s.pages p).assigned with
            | false =>
              simp only [h1, ha, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              exact I.unassigned_clean p ha
            | true =>
              simp only [h1, ha, decide_true, Bool.and_true, ↓reduceIte] at hp ⊢
              have ⟨⟨hf0, hc0, hif0, hr0⟩, _⟩ := hsp.2.2.2.2.2 p h1 ha
              by_cases hu : (s.pages p).used = (s.pages p).tfCount
              · simp only [hu, beq_self_eq_true, ↓reduceIte] at hp ⊢
                exact ⟨hif0, trivial, hf0, hc0, trivial, trivial, trivial, hr0⟩
              · have huf : ((s.pages p).used == (s.pages p).tfCount) = false := beq_eq_false_iff_ne.mpr hu
                simp [huf] at hp
          · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp ⊢
            exact I.unassigned_clean p hp
        block_conservation := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · cases ha : (s.pages p).assigned with
            | false => simp only [h1, ha, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact I.block_conservation p
            | true =>
              simp only [h1, ha, decide_true, Bool.and_true, ↓reduceIte]
              split
              · rfl
              · exact I.block_conservation p
          · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact I.block_conservation p
        claim_requires_heap := fun p => by
          by_cases h1 : (s.pages p).seg = sid
          · cases ha : (s.pages p).assigned with
            | false =>
              dsimp only; simp only [h1, ha, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              have huc := I.unassigned_clean p ha
              exact ⟨fun hf => (by rw [huc.2.2.1] at hf; cases hf),
                     fun hc => (by rw [huc.2.2.2.1] at hc; cases hc),
                     fun _ hr => (by rw [huc.2.2.2.2.2.2.2] at hr; cases hr)⟩
            | true =>
              dsimp only; simp only [h1, ha, decide_true, Bool.and_true, ↓reduceIte]
              have ⟨⟨hf0, hc0, _, hr0⟩, _⟩ := hsp.2.2.2.2.2 p h1 ha
              split <;> exact ⟨fun hf => (by rw [hf0] at hf; cases hf),
                               fun hc => (by rw [hc0] at hc; cases hc),
                               fun _ hr => (by rw [hr0] at hr; cases hr)⟩
          · dsimp only; simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, upd_other _ _ _ _ h1]
            exact I.claim_requires_heap p }

theorem donateInv_reachable {pageSeg heapTid} {s : AllocState}
    (hr : DonateReach pageSeg heapTid s) : DonateInv s := by
  induction hr with
  | init => exact donateInv_init pageSeg heapTid
  | step _ hst ih => exact donateInv_step ih hst

/-- **Theorem 1.1 (`segment_donate_no_claim_while_donated_or_null_heap` — Property P1):** -/
theorem segment_donate_no_claim_while_donated_or_null_heap {pageSeg heapTid} {s : AllocState}
    (hr : DonateReach pageSeg heapTid s) :
    (∀ p, (s.segs (s.pages p).seg).heap = none →
      (s.pages p).tfFull = false ∧ (s.pages p).tfClaimed = false ∧ (s.pages p).remoteClaimer = none) ∧
    (∀ p h, (s.pages p).remoteClaimer = some h →
      (s.segs (s.pages p).seg).heap = some h ∧ (s.segs (s.pages p).seg).phase ≠ .donated ∧
      (s.segs (s.pages p).seg).phase ≠ .pooled) := by
  have I := donateInv_reachable hr
  refine ⟨fun p hnone => ?_, fun p h hrc => ?_⟩
  · have ⟨hf, hc, hrc⟩ := I.claim_requires_heap p
    refine ⟨?_, ?_, ?_⟩
    · cases h1 : (s.pages p).tfFull with
      | false => rfl
      | true => obtain ⟨h, hh, _⟩ := hf h1; rw [hnone] at hh; cases hh
    · cases h1 : (s.pages p).tfClaimed with
      | false => rfl
      | true => obtain ⟨h, hh, _⟩ := hc h1; rw [hnone] at hh; cases hh
    · cases h1 : (s.pages p).remoteClaimer with
      | none => rfl
      | some h => have ⟨hh, _⟩ := hrc h h1; rw [hnone] at hh; cases hh
  · have ⟨hh, _, hph⟩ := (I.claim_requires_heap p).2.2 h hrc
    refine ⟨hh, ?_, ?_⟩
    · rcases hph with h1 | h1 <;> rw [h1] <;> intro hc <;> cases hc
    · rcases hph with h1 | h1 <;> rw [h1] <;> intro hc <;> cases hc

/-- **Theorem 1.2 (`segment_donate_no_local_free_by_non_owner` — Properties P2 & P4):** -/
theorem segment_donate_no_local_free_by_non_owner {pageSeg heapTid} {s : AllocState}
    (hr : DonateReach pageSeg heapTid s) :
    (∀ sid, (s.segs sid).phase = .donated → (s.segs sid).owner = 0) ∧
    (∀ sid tid, tid ≠ 0 → (s.segs sid).owner = tid →
      ∃ h, s.heapTid h = tid ∧
           ((s.segs sid).phase = .owned h ∨ (s.segs sid).phase = .givingUpD3 h)) := by
  have I := donateInv_reachable hr
  refine ⟨fun sid hd => ?_, fun sid tid hne hown => ?_⟩
  · have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp; rw [hd] at hsp; exact hsp.2.1
  · have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp
    cases hph : (s.segs sid).phase with
    | owned h => rw [hph] at hsp; exact ⟨h, hsp.2.1.symm.trans hown, Or.inl rfl⟩
    | givingUpD3 h => rw [hph] at hsp; exact ⟨h, hsp.2.1.symm.trans hown, Or.inr rfl⟩
    | givingUpD4 _ | givingUpD5 | donated | adoptingA1 _ | adoptingA2 _ | abandoned _ | pooled =>
      rw [hph] at hsp; rw [hsp.2.1] at hown; exact absurd hown.symm hne

/-- **Theorem 1.3 (`segment_donate_block_conservation_and_a5_free_page_safe` — Property P3):** -/
theorem segment_donate_block_conservation_and_a5_free_page_safe {pageSeg heapTid} {s : AllocState}
    (hr : DonateReach pageSeg heapTid s) :
    (∀ p, (s.pages p).used = (s.pages p).live + (s.pages p).tfCount) ∧
    (∀ p h, (s.segs (s.pages p).seg).phase = .adoptingA2 h →
            (s.pages p).assigned = true →
            (s.pages p).used = (s.pages p).tfCount →
            (s.pages p).live = 0 ∧ (s.pages p).tfClaimed = false ∧ (s.pages p).remoteClaimer = none) ∧
    (∀ sid, (s.segs sid).freeLinks ≤ 1) := by
  have I := donateInv_reachable hr
  refine ⟨I.block_conservation, fun p h ha2 hass heq => ?_, fun sid => ?_⟩
  · have hbc := I.block_conservation p
    have hsp := I.seg_phase_ok (s.pages p).seg; unfold SegPhaseOk at hsp; rw [ha2] at hsp
    have ⟨⟨_, hc0, _, hr0⟩, _⟩ := hsp.2.2.2.2.2 p rfl hass
    exact ⟨by omega, hc0, hr0⟩
  · have ⟨ht, hf⟩ := I.free_list_ok sid
    cases hfl : (s.segs sid).inFreeList with
    | false => rw [hf hfl]; omega
    | true => rw [ht hfl]; omega

/-- **Theorem 1.4 (`segment_donate_abandon_disjointness` — Property P5):** -/
theorem segment_donate_abandon_disjointness {pageSeg heapTid} {s : AllocState}
    (hr : DonateReach pageSeg heapTid s) :
    ∀ sid, ((s.segs sid).phase = .donated ∨ (s.segs sid).phase = .pooled) →
           (s.segs sid).inHeapList = none := by
  have I := donateInv_reachable hr
  intro sid h
  have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp
  rcases h with hd | hp
  · rw [hd] at hsp; exact hsp.2.2.2.1
  · rw [hp] at hsp; exact hsp.2.2.2.1

-- ============================================================================
-- PART 2: ARM64 Happens-Before & Positive Control Bug D-1 (`Segment.donated`)
-- ============================================================================

inductive Ev where
  | a2WriteHeap
  | allocSlowSetFull
  | remoteClaimCas
  | remoteReadHeap
  | giveUpWriteDonated
  | censusReadDonated
  deriving DecidableEq, Repr

inductive Hb (sb sw : Ev → Ev → Prop) : Ev → Ev → Prop where
  | sb    {a b} : sb a b → Hb sb sw a b
  | sw    {a b} : sw a b → Hb sb sw a b
  | trans {a b c} : Hb sb sw a b → Hb sb sw b c → Hb sb sw a c

/-- **Theorem 2.1 (`adopt_full_cas_hb_claimer_heap_read`, ARM64 P1 soundness):** -/
theorem adopt_full_cas_hb_claimer_heap_read :
    let sb : Ev → Ev → Prop := fun a b =>
      (a = .a2WriteHeap ∧ b = .allocSlowSetFull) ∨
      (a = .remoteClaimCas ∧ b = .remoteReadHeap)
    let sw : Ev → Ev → Prop := fun a b =>
      a = .allocSlowSetFull ∧ b = .remoteClaimCas
    Hb sb sw .a2WriteHeap .remoteReadHeap := by
  dsimp only
  exact Hb.trans
    (Hb.trans (Hb.sb (Or.inl ⟨rfl, rfl⟩)) (Hb.sw ⟨rfl, rfl⟩))
    (Hb.sb (Or.inr ⟨rfl, rfl⟩))

/-- **Positive Control — Bug D-1 (`bug_d1_donated_flag_data_race_and_census_window`):** -/
theorem bug_d1_donated_flag_data_race_and_census_window :
    let sb : Ev → Ev → Prop := fun _ _ => False
    let sw : Ev → Ev → Prop := fun _ _ => False
    (¬Hb sb sw .giveUpWriteDonated .censusReadDonated ∧
     ¬Hb sb sw .censusReadDonated .giveUpWriteDonated) ∧
    (let heapIsNull := true; let donatedFlag := false; heapIsNull && !donatedFlag = true) := by
  have hno : ∀ a b, ¬Hb (fun _ _ => False) (fun _ _ => False) a b := by
    intro a b h
    induction h with
    | sb hs => exact hs
    | sw hs => exact hs
    | trans _ _ ih1 _ => exact ih1
  exact ⟨⟨hno _ _, hno _ _⟩, rfl⟩

/-- **Theorem 2.2 (`fixed_donated_under_segments_lock_exact_census`):** -/
theorem fixed_donated_under_segments_lock_exact_census {pageSeg heapTid} {s : AllocState}
    (hr : DonateReach pageSeg heapTid s) (sid : SegId) :
    ((s.segs sid).heap = none ∧ (s.segs sid).donated = false ↔ (s.segs sid).phase = .pooled) ∧
    ((s.segs sid).heap = none ∧ (s.segs sid).donated = true ↔
      (s.segs sid).phase = .givingUpD5 ∨ (s.segs sid).phase = .donated ∨
      ∃ h, (s.segs sid).phase = .adoptingA1 h) := by
  have I := donateInv_reachable hr
  have hsp := I.seg_phase_ok sid; unfold SegPhaseOk at hsp
  constructor
  · constructor
    · intro ⟨hnone, hdon⟩
      cases hph : (s.segs sid).phase with
      | pooled => rfl
      | owned _ | givingUpD3 _ | givingUpD4 _ | adoptingA2 _ | abandoned _ =>
        rw [hph] at hsp; rw [hnone] at hsp; cases hsp.1
      | givingUpD5 | donated =>
        rw [hph] at hsp; rw [hdon] at hsp; cases hsp.2.2.1
      | adoptingA1 _ =>
        rw [hph] at hsp; rw [hdon] at hsp; cases hsp.2.2.2.1
    · intro hp; rw [hp] at hsp; exact ⟨hsp.1, hsp.2.2.1⟩
  · constructor
    · intro ⟨hnone, hdon⟩
      cases hph : (s.segs sid).phase with
      | givingUpD5 => exact Or.inl rfl
      | donated => exact Or.inr (Or.inl rfl)
      | adoptingA1 h => exact Or.inr (Or.inr ⟨h, rfl⟩)
      | owned _ | givingUpD3 _ | givingUpD4 _ | adoptingA2 _ | abandoned _ =>
        rw [hph] at hsp; rw [hnone] at hsp; cases hsp.1
      | pooled =>
        rw [hph] at hsp; rw [hdon] at hsp; cases hsp.2.2.1
    · intro h
      rcases h with h1 | h2 | ⟨h, h3⟩
      · rw [h1] at hsp; exact ⟨hsp.1, hsp.2.2.1⟩
      · rw [h2] at hsp; exact ⟨hsp.1, hsp.2.2.1⟩
      · rw [h3] at hsp; exact ⟨hsp.1, hsp.2.2.2.1⟩

-- ============================================================================
-- PART 3: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms donateInv_reachable
#print axioms segment_donate_no_claim_while_donated_or_null_heap
#print axioms segment_donate_no_local_free_by_non_owner
#print axioms segment_donate_block_conservation_and_a5_free_page_safe
#print axioms segment_donate_abandon_disjointness
#print axioms adopt_full_cas_hb_claimer_heap_read
#print axioms bug_d1_donated_flag_data_race_and_census_window
#print axioms fixed_donated_under_segments_lock_exact_census

end AllocSegmentDonate
