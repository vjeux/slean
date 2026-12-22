/-!
# Formal Verification of `.olean` Compacted-Region Validation, Pointer Relocation & `SharedRegions`

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the memory-safety, validation, relocation, and lifetime properties of:
- `engines/slean-olean-abi/src/validate.rs` (`Starts`, `starts_at` `rotate_right(3)` bit trick,
  `m_rc == 0` persistent invariant, `Policy::DATA` tag enforcement, children-before-parents DAG
  acyclicity, disjoint dependency range checks)
- `engines/slean-olean/src/layout.rs` (`Layout`, constructor/array/sarray/string/mpz/closure bounds)
- `engines/slean-olean-abi/src/reader.rs` (`Reader::fix` relocation bijection, `SharedRegions`
  `shared_read`/`shared_note`/`shared_release` reference-counted unmap safety, and **Positive
  Control Bug C-1**: unchecked `data_off + data_sz` at `reader.rs:872` and `off + 8` at L1174)

## Structure
- **Part 1:** Exact `u64::rotate_right(3)` bit-twiddling equivalence (`validate.rs:261–267`) and
  word-index / bit-offset bijection in `Starts` (`validate.rs:29–56`).
- **Part 2:** Positive controls for **Bug C-1** (`reader.rs:872` `data_off + data_sz` & L1174
  `off + 8` 64-bit modular wraparound) vs verified `checked_add` bounds checks.
- **Part 3:** Full compacted-region validation & relocation soundness:
  - `m_rc == 0` persistent invariant and `Policy::DATA` closure/mutable-state exclusion;
  - Children-before-parents DAG acyclicity (`off < at`) guaranteeing every object walk terminates
    and every pointer lands on an exact validated object start;
  - `Reader::fix` relocation bijection over own region + pairwise-disjoint dependency regions
    preserving scalars, alignment, bounds, and object-start identity.
- **Part 4:** Parametric `SharedRegions` (`shared_read`, `shared_note`, `shared_release`,
  `release`, `reader.rs:134–301`) transition system proving zero UAF on shared mappings, zero
  double-unmap/double-free, and exact holder accounting across concurrent reads & frees.
- **Part 5:** Axiom audit (`#print axioms`).
-/

namespace CompactedRegion

-- ============================================================================
-- Helper utilities
-- ============================================================================

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

def U64_MOD : Nat := 2 ^ 64
def WORD_LIMIT : Nat := 2 ^ 61

-- ============================================================================
-- PART 1: `starts_at` `u64::rotate_right(3)` Equivalence (`validate.rs:261–267`)
-- ============================================================================

/-- Exact 64-bit unsigned right-rotation by 3 bits: `rel.rotate_right(3)` (`validate.rs:262`). -/
def rotRight3_64 (rel : Nat) : Nat :=
  (rel % 8) * (2 ^ 61) + (rel / 8)

/-- **Theorem 1.1 (`starts_at_rotate_right_exact`, `validate.rs:261–267`):**
    For EVERY 64-bit offset `rel < 2^64` and EVERY word bound `wordsBelow <= 2^61` (always true
    for any region up to `2^64` bytes!):
    `rel.rotate_right(3) < wordsBelow` holds **IF AND ONLY IF**
    `rel` is 8-byte aligned (`rel % 8 = 0`) **AND** its word index `rel / 8 < wordsBelow`!
    Moreover, when it holds, `rotRight3_64 rel = rel / 8` and `rel = (rotRight3_64 rel) * 8`. -/
theorem starts_at_rotate_right_exact (rel wordsBelow : Nat)
    (hrel : rel < U64_MOD) (hwb : wordsBelow ≤ WORD_LIMIT) :
    (rotRight3_64 rel < wordsBelow ↔ rel % 8 = 0 ∧ rel / 8 < wordsBelow) ∧
    (rotRight3_64 rel < wordsBelow → rotRight3_64 rel = rel / 8 ∧ rel = (rotRight3_64 rel) * 8) := by
  unfold rotRight3_64 U64_MOD WORD_LIMIT at *
  have h1 : (rel % 8 * 2 ^ 61 + rel / 8 < wordsBelow ↔ rel % 8 = 0 ∧ rel / 8 < wordsBelow) := by
    constructor
    · intro hlt
      have hmod0 : rel % 8 = 0 := by
        by_cases hm : rel % 8 = 0
        · exact hm
        · have hge1 : 1 ≤ rel % 8 := by omega
          have hmul : 2 ^ 61 ≤ rel % 8 * 2 ^ 61 := by
            calc 2 ^ 61 = 1 * 2 ^ 61 := by omega
              _ ≤ rel % 8 * 2 ^ 61 := Nat.mul_le_mul_right (2 ^ 61) hge1
          omega
      rw [hmod0] at hlt; simp at hlt; exact ⟨hmod0, hlt⟩
    · intro ⟨hmod0, hdiv⟩
      rw [hmod0]; simp [hdiv]
  refine ⟨h1, fun hlt => ?_⟩
  have hmod0 : rel % 8 = 0 := (h1.mp hlt).1
  rw [hmod0]; simp only [Nat.zero_mul, Nat.zero_add]
  exact ⟨trivial, by omega⟩

/-- **Theorem 1.2 (`starts_bitset_index_in_bounds`, `validate.rs:34–51`):**
    `Starts::with_len(len)` allocates `numWords = (((len + 7) / 8) + 63) / 64` 64-bit words.
    For EVERY 8-byte-aligned offset `off < len`, its bitset word index `(off / 8) / 64` is
    STRICTLY less than `numWords` (never panics on `self.words[w / 64]` at `validate.rs:41`!)
    and `(w / 64, w % 64)` uniquely identifies `off`! -/
theorem starts_bitset_index_in_bounds (len off : Nat) (hlt : off < len) (halign : off % 8 = 0) :
    let numWords := (((len + 7) / 8) + 63) / 64
    let w := off / 8
    w / 64 < numWords ∧ (w / 64) * 64 + (w % 64) = w ∧ w * 8 = off := by
  dsimp only
  omega

/-- **Theorem 1.3 (`starts_bitset_injective`):** Two 8-byte-aligned offsets `off1, off2` share
    the same `(wordIndex, bitIndex)` in `Starts` iff `off1 = off2`. -/
theorem starts_bitset_injective (off1 off2 : Nat) (ha1 : off1 % 8 = 0) (ha2 : off2 % 8 = 0)
    (hw : (off1 / 8) / 64 = (off2 / 8) / 64) (hb : (off1 / 8) % 64 = (off2 / 8) % 64) :
    off1 = off2 := by
  omega

-- ============================================================================
-- PART 2: Positive Controls — Bug C-1 (`reader.rs:872` & `reader.rs:1174`)
-- ============================================================================

def HEADER_SIZE : Nat := 88  -- `olean_header` (88 bytes)

/-- **Positive Control — Bug C-1a (`bug_c1_v3_header_data_off_wraparound`, `reader.rs:872`):**
    In `engines/slean-olean-abi/src/reader.rs:870–872`, `data_off = HEADER_SIZE + 8 = 96`,
    `data_sz = ds`, and `p = (data_off + data_sz) % 2^64` is computed WITHOUT `checked_add`
    before line 959's bounds check. For `ds = 2^64 - 89` (`0xffff_ffff_ffff_ffa7`) on a 256-byte
    file, `p` wraps to `7 < 256` (passing `u32_at(p)` by reading the header magic bytes!),
    whereas `checked_add` rejects it immediately (`data_off + ds >= 2^64`)! -/
theorem bug_c1_v3_header_data_off_wraparound :
    let fileSize : Nat := 256
    let dataOff : Nat := HEADER_SIZE + 8
    let ds : Nat := U64_MOD - 89
    ds < U64_MOD ∧
    -- Unchecked 64-bit wrapping addition lands INSIDE `[0, fileSize)`:
    (dataOff + ds) % U64_MOD = 7 ∧ (dataOff + ds) % U64_MOD + 4 ≤ fileSize ∧
    -- Exact (overflow-checked) addition exceeds `U64_MOD` (and `fileSize`):
    U64_MOD ≤ dataOff + ds := by
  unfold HEADER_SIZE U64_MOD
  decide

/-- **Positive Control — Bug C-1b (`bug_c1_closure_offset_wraparound`, `reader.rs:1174`):**
    In `engines/slean-olean-abi/src/reader.rs:1174`, `if off + 8 > self.size` uses unchecked
    64-bit addition: for `off = 2^64 - 4` and `self.size = 64`, `(off + 8) % 2^64 = 4 <= 64`
    passes the guard even though `off >= self.size`, whereas `off + 8 <= self.size` in exact
    arithmetic (`checked_add`) rejects it! -/
theorem bug_c1_closure_offset_wraparound :
    let selfSize : Nat := 64
    let off : Nat := U64_MOD - 4
    off < U64_MOD ∧
    (off + 8) % U64_MOD ≤ selfSize ∧
    selfSize < off + 8 := by
  unfold U64_MOD
  decide

/-- **Theorem 2.1 (`checked_add_bounds_sound`):** Checking `a + b < U64_MOD ∧ a + b ≤ limit`
    (Rust's `a.checked_add(b).is_some_and(|e| e <= limit)`) guarantees exact non-wrapping bounds
    `a ≤ limit`, `b ≤ limit`, and `(a + b) % U64_MOD = a + b ≤ limit`. -/
theorem checked_add_bounds_sound (a b limit : Nat)
    (hno_ov : a + b < U64_MOD) (hle : a + b ≤ limit) :
    a ≤ limit ∧ b ≤ limit ∧ (a + b) % U64_MOD = a + b ∧ (a + b) % U64_MOD ≤ limit := by
  rw [Nat.mod_eq_of_lt hno_ov]; omega

-- ============================================================================
-- PART 3: Region Validation (`m_rc == 0`, DAG Acyclicity) & Relocation Bijection
-- ============================================================================

/-- Descriptor of a mapped region (own region or dependency region) for validation & relocation:
    - `base`: original base address written in the `.olean` header (`base_addr + data_off`);
    - `begin`: actual runtime memory address where the data section sits (`buffer + data_off`);
    - `size`: length of the data section in bytes;
    - `starts`: set of valid 8-byte-aligned object-start offsets inside `[8, size)`. -/
structure RegionDesc where
  base   : Nat
  begin  : Nat
  size   : Nat
  starts : Nat → Bool

def inRange (lo sz a : Nat) : Prop := lo ≤ a ∧ a < lo + sz

/-- Pairwise disjointness of two half-open intervals `[lo1, lo1+sz1)` and `[lo2, lo2+sz2)`. -/
def rangesDisjoint (lo1 sz1 lo2 sz2 : Nat) : Prop :=
  lo1 + sz1 ≤ lo2 ∨ lo2 + sz2 ≤ lo1

/-- Exact `Reader::fix` relocation map (`reader.rs:1138–1155`) on a scalar or pointer word `v`,
    given `own` and sorted pairwise-disjoint dependency list `deps`. -/
def fixPtr (own : RegionDesc) (deps : List RegionDesc) (v : Nat) : Option Nat :=
  if v % 2 = 1 then some v
  else if own.base ≤ v ∧ v < own.base + own.size then
    some (own.begin + (v - own.base))
  else
    match deps.find? (fun d => decide (d.base ≤ v ∧ v < d.base + d.size)) with
    | some d => some (d.begin + (v - d.base))
    | none   => none

/-- Validation predicate for a pointer word `v` inside an object at offset `atOff` (`validate.rs:288–337`):
    - either a boxed scalar (`v % 2 = 1`),
    - or a pointer into `own` strictly BEFORE `atOff` (`off < atOff` — children before parents!) at an object start,
    - or a pointer into some dependency `d ∈ deps` at a validated object start of `d`. -/
def validPtr (own : RegionDesc) (deps : List RegionDesc) (atOff v : Nat) : Prop :=
  v % 2 = 1 ∨
  (own.base ≤ v ∧ v < own.base + own.size ∧ v - own.base < atOff ∧ own.starts (v - own.base) = true) ∨
  (∃ d ∈ deps, d.base ≤ v ∧ v < d.base + d.size ∧ d.starts (v - d.base) = true)

/-- **Theorem 3.1 (`validated_region_dag_acyclic`, `validate.rs:212, 309`):**
    If every object in `own` at offset `atOff` has all non-scalar own-region pointers strictly
    satisfying `off < atOff`, then the intra-region pointer graph is strictly **acyclic**
    (every step strictly decreases the object's byte offset in `Nat`, so no object can reach
    itself in `k >= 1` hops and every traversal terminates!). -/
inductive IntraPath (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | single {a b} : edge a b → IntraPath edge a b
  | step   {a b c} : edge a b → IntraPath edge b c → IntraPath edge a c

theorem validated_region_dag_acyclic {edge : Nat → Nat → Prop}
    (hdec : ∀ a b, edge a b → b < a) :
    ∀ a b, IntraPath edge a b → b < a ∧ a ≠ b := by
  intro a b hp
  have hlt : b < a := by
    induction hp with
    | single h => exact hdec _ _ h
    | step h _ ih => exact Nat.lt_trans ih (hdec _ _ h)
  exact ⟨hlt, Nat.ne_of_gt hlt⟩

/-- **Theorem 3.2 (`relocation_preserves_validity_and_alignment`, `reader.rs:1138–1155` & `1213–1226`):**
    Suppose `own` and all `d ∈ deps` have:
    - 8-byte-aligned `base` and `begin` addresses (`base % 8 = 0`, `begin % 8 = 0`);
    - `own` disjoint from every `d ∈ deps` (`rangesDisjoint own.base own.size d.base d.size`);
    - pairwise-disjoint `base` ranges among `deps` (checked at `reader.rs:1213–1219`!).
    Then for EVERY validated pointer `v` (`validPtr own deps atOff v`):
    1. `fixPtr own deps v` ALWAYS succeeds (`= some v'`, NEVER fails with out-of-bounds!);
    2. If `v` is a scalar (`v % 2 = 1`), `v' = v` (scalars are unchanged);
    3. If `v` points to an object start in `own` at offset `off = v - own.base`, then
       `v' = own.begin + off`, `v' ∈ [own.begin, own.begin + own.size)`, and `v' % 8 = 0` (when `off % 8 = 0`);
    4. If `v` points to an object start in `d ∈ deps` at offset `off = v - d.base`, then
       `v' = d.begin + off`, `v' ∈ [d.begin, d.begin + d.size)`, and `v' % 8 = 0` (when `off % 8 = 0`);
    5. When `own.begin = own.base` and every `d.begin = d.base` (the fast path `reader.rs:1204`!),
       `fixPtr own deps v = some v` (relocation is literally the identity!). -/
theorem relocation_preserves_validity_and_alignment
    (own : RegionDesc) (deps : List RegionDesc) (atOff v : Nat)
    (hown_align : own.base % 8 = 0 ∧ own.begin % 8 = 0)
    (hdeps_align : ∀ d ∈ deps, d.base % 8 = 0 ∧ d.begin % 8 = 0)
    (hown_disj : ∀ d ∈ deps, rangesDisjoint own.base own.size d.base d.size)
    (hdeps_disj : ∀ d1 ∈ deps, ∀ d2 ∈ deps, d1 ≠ d2 → rangesDisjoint d1.base d1.size d2.base d2.size)
    (hown_starts_aligned : ∀ off, own.starts off = true → off % 8 = 0)
    (hdeps_starts_aligned : ∀ d ∈ deps, ∀ off, d.starts off = true → off % 8 = 0)
    (hval : validPtr own deps atOff v) :
    ∃ v', fixPtr own deps v = some v' ∧
      (v % 2 = 1 → v' = v) ∧
      (v % 2 = 0 → own.base ≤ v ∧ v < own.base + own.size →
        v' = own.begin + (v - own.base) ∧ inRange own.begin own.size v' ∧ v' % 8 = 0) ∧
      (v % 2 = 0 → ∀ d ∈ deps, d.base ≤ v ∧ v < d.base + d.size →
        v' = d.begin + (v - d.base) ∧ inRange d.begin d.size v' ∧ v' % 8 = 0) ∧
      (own.begin = own.base ∧ (∀ d ∈ deps, d.begin = d.base) → v' = v) := by
  -- Helper: if `v` is in `d ∈ ds` and `ds` are pairwise disjoint, `find?` returns `some d`.
  have hfind_dep : ∀ ds : List RegionDesc,
      (∀ d1 ∈ ds, ∀ d2 ∈ ds, d1 ≠ d2 → rangesDisjoint d1.base d1.size d2.base d2.size) →
      ∀ d ∈ ds, d.base ≤ v ∧ v < d.base + d.size →
      ds.find? (fun d' => decide (d'.base ≤ v ∧ v < d'.base + d'.size)) = some d := by
    intro ds
    induction ds with
    | nil => intro _ d hd; cases hd
    | cons x rest ih =>
      intro hdd d hd hdv
      simp only [List.find?_cons]
      by_cases hxd : x = d
      · subst hxd; simp [hdv]
      · have hdisj := hdd x (List.mem_cons_self ..) d hd hxd
        have hnotx : ¬(x.base ≤ v ∧ v < x.base + x.size) := by
          unfold rangesDisjoint at hdisj; omega
        simp only [hnotx, decide_false]
        have hd_rest : d ∈ rest := by
          rcases List.mem_cons.mp hd with rfl | hr
          · exact absurd rfl hxd
          · exact hr
        exact ih (fun a ha b hb hne => hdd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne) d hd_rest hdv
  rcases hval with hsc | ⟨hlo, hhi, _, hst⟩ | ⟨d, hd, hlo, hhi, hst⟩
  · -- Scalar case
    exact ⟨v, by simp [fixPtr, hsc], fun _ => rfl, fun hev _ => by omega, fun hev _ _ _ => by omega, fun _ => rfl⟩
  · -- Own-region pointer case
    have hoff_align : (v - own.base) % 8 = 0 := hown_starts_aligned (v - own.base) hst
    have hnot_odd : ¬(v % 2 = 1) := by omega
    refine ⟨own.begin + (v - own.base), ?_, fun h => by omega, ?_, ?_, ?_⟩
    · unfold fixPtr; simp [hnot_odd, hlo, hhi]
    · intro _ _; exact ⟨rfl, ⟨by omega, by omega⟩, by omega⟩
    · intro _ d hd ⟨hdlo, hdhi⟩
      have hdisj := hown_disj d hd; unfold rangesDisjoint at hdisj; omega
    · intro ⟨hbe, _⟩; rw [hbe]; omega
  · -- Dependency-region pointer case
    have hoff_align : (v - d.base) % 8 = 0 := hdeps_starts_aligned d hd (v - d.base) hst
    have ⟨hd_ba, hd_bg⟩ := hdeps_align d hd
    have hnot_odd : ¬(v % 2 = 1) := by omega
    have hnot_own : ¬(own.base ≤ v ∧ v < own.base + own.size) := by
      have hdisj := hown_disj d hd; unfold rangesDisjoint at hdisj; omega
    have hf := hfind_dep deps hdeps_disj d hd ⟨hlo, hhi⟩
    refine ⟨d.begin + (v - d.base), ?_, fun h => by omega, ?_, ?_, ?_⟩
    · unfold fixPtr; simp only [hnot_odd, hnot_own, ↓reduceIte]; rw [hf]
    · intro _ hown_in; exact absurd hown_in hnot_own
    · intro _ d' hd' ⟨hdlo, hdhi⟩
      have hdeq : d' = d := by
        by_cases hne : d' = d
        · exact hne
        · have hdisj := hdeps_disj d' hd' d hd hne; unfold rangesDisjoint at hdisj; omega
      subst hdeq
      exact ⟨rfl, ⟨by omega, by omega⟩, by omega⟩
    · intro ⟨_, hdb⟩; rw [hdb d hd]; omega

/-- **Theorem 3.3 (`relocation_injective_on_disjoint_runtime_ranges`):**
    If two non-scalar validated pointers `v1, v2` relocate to the SAME runtime address `v'`
    and the runtime destination ranges `[own.begin, own.begin + own.size)` and
    `[d.begin, d.begin + d.size)` are pairwise disjoint, then `v1 = v2` (relocation NEVER
    aliases two distinct objects onto the same address!). -/
theorem relocation_injective_on_disjoint_runtime_ranges
    (lo1 bg1 sz1 lo2 bg2 sz2 v1 v2 : Nat)
    (h1 : lo1 ≤ v1 ∧ v1 < lo1 + sz1) (h2 : lo2 ≤ v2 ∧ v2 < lo2 + sz2)
    (hdisj : rangesDisjoint bg1 sz1 bg2 sz2) :
    bg1 + (v1 - lo1) ≠ bg2 + (v2 - lo2) := by
  unfold rangesDisjoint at hdisj; omega

/-- **Theorem 3.4 (`policy_data_enforces_persistent_no_code`, `validate.rs:173, 247`):**
    Under `Policy::DATA` (`allowCode = false`), every validated object header satisfies:
    1. `m_rc = 0` (persistent — `lean_inc`/`lean_dec` never modify or free it into the region!);
    2. `tag` is NEVER `CLOSURE (245)`, `THUNK (251)`, `TASK (252)`, `REF (253)`, `PROMISE (244)`,
       `EXTERNAL (254)`, or `RESERVED (255)` (data-only regions contain ZERO code pointers and
       ZERO mutable state!). -/
def policyDataAllowsHeader (rc tag : Nat) : Bool :=
  (rc == 0) &&
  (tag ≤ 243 || tag == 246 || tag == 248 || tag == 249 || tag == 250)

theorem policy_data_enforces_persistent_no_code (rc tag : Nat)
    (hok : policyDataAllowsHeader rc tag = true) :
    rc = 0 ∧ tag ≠ 244 ∧ tag ≠ 245 ∧ tag ≠ 251 ∧ tag ≠ 252 ∧ tag ≠ 253 ∧ tag ≠ 254 ∧ tag ≠ 255 := by
  unfold policyDataAllowsHeader at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨rfl, ht⟩ := hok
  omega

-- ============================================================================
-- PART 4: `SharedRegions` Reference-Counted Lifetime & Unmap Safety (`reader.rs:134–301`)
-- ============================================================================

abbrev BufAddr := Nat
abbrev PathId := Nat
abbrev SrcId := Nat
abbrev ReaderId := Nat

/-- Physical OS mapping / heap buffer status (`reader.rs:274–301`). -/
inductive BufStatus where
  | unalloc
  | mapped (path : PathId) (source : SrcId)
  | unmapped
  deriving DecidableEq, Repr

/-- Entry in `SharedRegions::by_buffer` (`reader.rs:134–145`). -/
structure SharedEntry where
  path   : PathId
  source : SrcId
  refs   : Nat
  deriving DecidableEq, Repr

/-- State of `SharedRegions` + active callers holding loaded regions (`reader.rs:149–301`):
    - `bufs`: OS mapping state of each buffer address;
    - `byBuffer`: `SharedRegions::by_buffer`;
    - `latest`: `SharedRegions::latest`;
    - `holders`: number of active `CompactedRegion` handles currently holding each buffer;
    - `unmapCount`: number of times `unmap_at`/`free` was called on each buffer! -/
structure SharedState where
  bufs       : BufAddr → BufStatus
  byBuffer   : BufAddr → Option SharedEntry
  latest     : PathId → Option BufAddr
  holders    : BufAddr → Nat
  unmapCount : BufAddr → Nat

def initSharedState : SharedState :=
  { bufs       := fun _ => .unalloc
    byBuffer   := fun _ => none
    latest     := fun _ => none
    holders    := fun _ => 0
    unmapCount := fun _ => 0 }

inductive SharedStep : SharedState → SharedState → Prop where
  /-- Fresh `read_file_with` + `shared_note` (`reader.rs:212–238, 501`): maps fresh `buf`,
      inserts into `by_buffer` with `refs = 1`, updates `latest[path] = some buf`, gives caller 1 handle. -/
  | freshNote (buf : BufAddr) (path : PathId) (src : SrcId) {s}
      (hunalloc : s.bufs buf = .unalloc) :
      SharedStep s
        { s with
          bufs     := upd s.bufs buf (.mapped path src)
          byBuffer := upd s.byBuffer buf (some { path := path, source := src, refs := 1 })
          latest   := upd s.latest path (some buf)
          holders  := upd s.holders buf 1 }
  /-- `shared_read` hit (`reader.rs:178–207`): re-checks `by_buffer[buf]` matches `(path, src)`
      under lock, increments `refs` by 1, gives caller 1 handle to the existing mapping. -/
  | sharedRead (buf : BufAddr) (path : PathId) (src : SrcId) (e : SharedEntry) {s}
      (hbuf : s.byBuffer buf = some e)
      (hpath : e.path = path)
      (hsrc : e.source = src) :
      SharedStep s
        { s with
          byBuffer := upd s.byBuffer buf (some { e with refs := e.refs + 1 })
          holders  := upd s.holders buf (s.holders buf + 1) }
  /-- `shared_release` non-last (`reader.rs:243–250`): `refs > 1`, decrements `refs` & `holders`,
      returns `false` (does NOT call `release`/`unmap_at`!). -/
  | releaseNonLast (buf : BufAddr) (e : SharedEntry) {s}
      (hbuf : s.byBuffer buf = some e)
      (hgt1 : 1 < e.refs) :
      SharedStep s
        { s with
          byBuffer := upd s.byBuffer buf (some { e with refs := e.refs - 1 })
          holders  := upd s.holders buf (s.holders buf - 1) }
  /-- `shared_release` last + `release` (`reader.rs:251–257, 274–301`): `refs = 1`, removes `buf`
      from `by_buffer` (and from `latest[e.path]` if it points to `buf`), decrements `holders` to 0,
      and calls `unmap_at`/`free` ONCE! -/
  | releaseLastAndUnmap (buf : BufAddr) (e : SharedEntry) {s}
      (hbuf : s.byBuffer buf = some e)
      (heq1 : e.refs = 1) :
      SharedStep s
        { s with
          bufs       := upd s.bufs buf .unmapped
          byBuffer   := upd s.byBuffer buf none
          latest     := if s.latest e.path = some buf then upd s.latest e.path none else s.latest
          holders    := upd s.holders buf (s.holders buf - 1)
          unmapCount := upd s.unmapCount buf (s.unmapCount buf + 1) }

inductive SharedReach : SharedState → Prop where
  | init : SharedReach initSharedState
  | step {s s'} : SharedReach s → SharedStep s s' → SharedReach s'

structure SharedInv (s : SharedState) : Prop where
  entry_mapped  : ∀ buf e, s.byBuffer buf = some e →
                    s.bufs buf = .mapped e.path e.source ∧ 1 ≤ e.refs ∧ s.holders buf = e.refs
  none_no_hold  : ∀ buf, s.byBuffer buf = none → s.holders buf = 0
  unalloc_clean : ∀ buf, s.bufs buf = .unalloc →
                    s.byBuffer buf = none ∧ s.holders buf = 0 ∧ s.unmapCount buf = 0
  mapped_clean  : ∀ buf p src, s.bufs buf = .mapped p src →
                    s.unmapCount buf = 0 ∧ ∃ e, s.byBuffer buf = some e
  unmapped_once : ∀ buf, s.bufs buf = .unmapped →
                    s.byBuffer buf = none ∧ s.holders buf = 0 ∧ s.unmapCount buf = 1

/-- **Theorem 4.1 (`shared_regions_no_uaf_or_double_unmap`, `reader.rs:134–301`, spec 011 FR32):**
    In EVERY reachable state of `SharedRegions`:
    1. **Zero UAF:** whenever ANY caller holds a `CompactedRegion` handle (`holders buf > 0`),
       the buffer is `.mapped` (NEVER `.unalloc`, NEVER `.unmapped`) and `unmapCount buf = 0`;
    2. **Zero double-unmap / double-free:** for EVERY buffer, `unmapCount buf <= 1`, and once
       `.unmapped`, `holders buf = 0`, `byBuffer buf = none` (no future `shared_read` can ever
       re-hand it out!), and `unmapCount buf = 1`!
    3. **Exact holder accounting:** `byBuffer buf = some e → holders buf = e.refs >= 1`. -/
theorem shared_regions_no_uaf_or_double_unmap {s : SharedState} (hr : SharedReach s) :
    (∀ buf, 0 < s.holders buf → (∃ p src, s.bufs buf = .mapped p src) ∧ s.unmapCount buf = 0) ∧
    (∀ buf, s.unmapCount buf ≤ 1) ∧
    (∀ buf, s.bufs buf = .unmapped → s.holders buf = 0 ∧ s.byBuffer buf = none ∧ s.unmapCount buf = 1) ∧
    (∀ buf e, s.byBuffer buf = some e → s.holders buf = e.refs ∧ 1 ≤ e.refs) := by
  have hinv : SharedInv s := by
    induction hr with
    | init =>
      exact
        { entry_mapped := fun _ _ h => by simp [initSharedState] at h
          none_no_hold := fun _ _ => rfl
          unalloc_clean := fun _ _ => ⟨rfl, rfl, rfl⟩
          mapped_clean := fun _ _ _ h => by simp [initSharedState] at h
          unmapped_once := fun _ h => by simp [initSharedState] at h }
    | @step s0 _ _ hst ih =>
      cases hst with
      | freshNote buf path src hun =>
        have ⟨_, _, hu0⟩ := ih.unalloc_clean buf hun
        refine
          { entry_mapped := fun b e hb => by
              by_cases h : b = buf
              · subst h; simp only [upd_same, Option.some.injEq] at hb; subst hb; simp [upd_same]
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.entry_mapped b e hb
            none_no_hold := fun b hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.none_no_hold b hb
            unalloc_clean := fun b hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.unalloc_clean b hb
            mapped_clean := fun b p src' hb => by
              by_cases h : b = buf
              · subst h; simp only [upd_same]; exact ⟨hu0, _, rfl⟩
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.mapped_clean b p src' hb
            unmapped_once := fun b hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.unmapped_once b hb }
      | sharedRead buf path src e hbuf hpath hsrc =>
        have ⟨hmap, hge1, hhold⟩ := ih.entry_mapped buf e hbuf
        refine
          { entry_mapped := fun b e' hb => by
              by_cases h : b = buf
              · subst h; simp only [upd_same, Option.some.injEq] at hb; subst hb
                exact ⟨hmap, by dsimp only; omega, by dsimp only; simp [upd_same]; omega⟩
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.entry_mapped b e' hb
            none_no_hold := fun b hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.none_no_hold b hb
            unalloc_clean := fun b hb => by
              have hne : b ≠ buf := fun heq => by rw [heq, hmap] at hb; cases hb
              simp only [upd_other _ _ _ _ hne]; exact ih.unalloc_clean b hb
            mapped_clean := fun b p src' hb => by
              by_cases h : b = buf
              · subst h; exact ⟨(ih.mapped_clean b p src' hb).1, { e with refs := e.refs + 1 }, by simp [upd_same]⟩
              · simp only [upd_other _ _ _ _ h]; exact ih.mapped_clean b p src' hb
            unmapped_once := fun b hb => by
              have hne : b ≠ buf := fun heq => by rw [heq, hmap] at hb; cases hb
              simp only [upd_other _ _ _ _ hne]; exact ih.unmapped_once b hb }
      | releaseNonLast buf e hbuf hgt1 =>
        have ⟨hmap, hge1, hhold⟩ := ih.entry_mapped buf e hbuf
        refine
          { entry_mapped := fun b e' hb => by
              by_cases h : b = buf
              · subst h; simp only [upd_same, Option.some.injEq] at hb; subst hb
                exact ⟨hmap, by dsimp only; omega, by dsimp only; simp [upd_same]; omega⟩
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.entry_mapped b e' hb
            none_no_hold := fun b hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.none_no_hold b hb
            unalloc_clean := fun b hb => by
              have hne : b ≠ buf := fun heq => by rw [heq, hmap] at hb; cases hb
              simp only [upd_other _ _ _ _ hne]; exact ih.unalloc_clean b hb
            mapped_clean := fun b p src' hb => by
              by_cases h : b = buf
              · subst h; exact ⟨(ih.mapped_clean b p src' hb).1, { e with refs := e.refs - 1 }, by simp [upd_same]⟩
              · simp only [upd_other _ _ _ _ h]; exact ih.mapped_clean b p src' hb
            unmapped_once := fun b hb => by
              have hne : b ≠ buf := fun heq => by rw [heq, hmap] at hb; cases hb
              simp only [upd_other _ _ _ _ hne]; exact ih.unmapped_once b hb }
      | releaseLastAndUnmap buf e hbuf heq1 =>
        have ⟨hmap, _, hhold⟩ := ih.entry_mapped buf e hbuf
        have ⟨hu0, _⟩ := ih.mapped_clean buf e.path e.source hmap
        refine
          { entry_mapped := fun b e' hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.entry_mapped b e' hb
            none_no_hold := fun b hb => by
              by_cases h : b = buf
              · subst h; simp only [upd_same]; omega
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.none_no_hold b hb
            unalloc_clean := fun b hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.unalloc_clean b hb
            mapped_clean := fun b p src' hb => by
              by_cases h : b = buf
              · subst h; simp [upd_same] at hb
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.mapped_clean b p src' hb
            unmapped_once := fun b hb => by
              by_cases h : b = buf
              · subst h; simp only [upd_same]; exact ⟨trivial, by omega, by omega⟩
              · simp only [upd_other _ _ _ _ h] at hb ⊢; exact ih.unmapped_once b hb }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro buf hpos
    cases hst : s.bufs buf with
    | unalloc => have ⟨_, h0, _⟩ := hinv.unalloc_clean buf hst; omega
    | unmapped => have ⟨_, h0, _⟩ := hinv.unmapped_once buf hst; omega
    | mapped p src => exact ⟨⟨p, src, rfl⟩, (hinv.mapped_clean buf p src hst).1⟩
  · intro buf
    cases hst : s.bufs buf with
    | unalloc => have ⟨_, _, h0⟩ := hinv.unalloc_clean buf hst; omega
    | mapped p src => have ⟨h0, _⟩ := hinv.mapped_clean buf p src hst; omega
    | unmapped => have ⟨_, _, h1⟩ := hinv.unmapped_once buf hst; omega
  · intro buf h; obtain ⟨a, b, c⟩ := hinv.unmapped_once buf h; exact ⟨b, a, c⟩
  · intro buf e hb; obtain ⟨_, h1, h2⟩ := hinv.entry_mapped buf e hb; exact ⟨h2, h1⟩

-- ============================================================================
-- PART 5: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms starts_at_rotate_right_exact
#print axioms starts_bitset_index_in_bounds
#print axioms starts_bitset_injective
#print axioms bug_c1_v3_header_data_off_wraparound
#print axioms bug_c1_closure_offset_wraparound
#print axioms checked_add_bounds_sound
#print axioms validated_region_dag_acyclic
#print axioms relocation_preserves_validity_and_alignment
#print axioms relocation_injective_on_disjoint_runtime_ranges
#print axioms policy_data_enforces_persistent_no_code
#print axioms shared_regions_no_uaf_or_double_unmap

end CompactedRegion
