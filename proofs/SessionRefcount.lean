/-!
# Formal Verification of `slean`'s Hybrid ST/MT/Persistent Refcount, `make_mut`, and `Session` Lifecycle

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the memory-safety and isolation properties of:
- `engines/slean-rt-core/src/lean.rs` (`LEAN_RC_STICKY`, `LEAN_RC_STICKY_DROP`, `LEAN_RC_INC_MAX`,
  `LEAN_RC_STUCK_ST`, `lean_is_st`, `lean_is_mt`, `lean_is_persistent`, `lean_is_unstuck_mt`,
  `lean_is_never_freed`, `lean_inc_ref_n`, `lean_dec_ref`)
- `engines/slean-rt-core/src/object.rs` (`lean_inc_ref_huge_n`, `lean_dec_ref_cold`, `lean_mark_mt`,
  `lean_mark_persistent`, `freeze_shared`, `freeze_persistent`, `freeze_count`, `lean_array_push`
  spec 010 FR53, `lean_st_ref_get`/`take`/`put`/`swap`)
- `engines/lean-obj/src/obj.rs` (`Obj::make_mut` exclusive `-1 -> +1` demotion + Acquire fence)
- `engines/lean-obj/src/threads.rs` (`Shared`, `Persistent`, `PersistentCell`)
- `engines/slean-olean-abi/src/import.rs` (`Life::Shared`: the cells of an import's maps that begin with the count -1, and their arrays, with -2)
- `engines/slean-rt-core/src/session.rs` (`enable`, `freeze`, `run_pristine_tracking`, `GLOBAL_CELL`
  copy-on-write `Session::cell`, `Bound` RAII nesting, sharded `TASKS` accounting, `Session::drop`,
  spec 044 FR1–FR4, FR9–FR10, DEC-8, OQ2)

## Structure
- **Part 1:** Exact 32-bit two's-complement refcount zones, ST overflow into `StuckSt`,
  `lean_mark_mt` encoding & count preservation, and `2^28` sticky-zone CAS concurrency margins.
- **Part 2:** C++20 release/acquire happens-before model + positive-control counterexample for
  **Bug R-1** (`object.rs:959` `lean_array_push` checking `lean_internal_get_rc(a) == -1` with
  `Ordering::Relaxed` and no `fence(Ordering::Acquire)`), contrasted with the verified Acquire-fence
  protocol (`engines/lean-obj/src/obj.rs:236` `Obj::make_mut` and fixed `lean_array_push`).
- **Part 3:** Parametric hybrid ST/MT/Persistent/Sticky object-graph + `make_mut` + MT ref-cell
  transition system (arbitrary unbounded `ObjId`, `ThreadId`, `RefId`), proving exact reference
  accounting, ST thread-locality, MT-closedness, no-UAF/no-double-free, and soundness of
  `Obj::make_mut`'s exclusive MT-to-ST (`-1 -> +1`) demotion.
  An object that's made with the count -1 of what's shared already is one that was made and then marked
  (`shared_at_once`), which is how an import makes its maps for a session.
- **Part 4:** Parametric `Session` lifecycle, `GLOBAL_CELL` COW isolation, thread-scoped
  `run_pristine_tracking`, `Bound` RAII restoration, and sharded `TASKS` accounting.
- **Part 5:** Axiom checks (`#print axioms`) confirming only standard Lean 4 axioms.
-/

namespace SessionRefcount

-- ============================================================================
-- Helper utilities
-- ============================================================================

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

def upd2 {α : Type} (f : Nat → Nat → α) (k1 k2 : Nat) (v : α) : Nat → Nat → α :=
  fun x y => if x = k1 ∧ y = k2 then v else f x y

@[simp] theorem upd2_same {α : Type} (f : Nat → Nat → α) (k1 k2 : Nat) (v : α) :
    upd2 f k1 k2 v k1 k2 = v := by simp [upd2]

theorem upd2_other {α : Type} (f : Nat → Nat → α) (k1 k2 x y : Nat) (v : α)
    (h : x ≠ k1 ∨ y ≠ k2) : upd2 f k1 k2 v x y = f x y := by
  unfold upd2
  have hne : ¬(x = k1 ∧ y = k2) := by
    intro ⟨h1, h2⟩
    rcases h with hx | hy
    · exact hx h1
    · exact hy h2
  simp [hne]

-- ============================================================================
-- PART 1: 32-bit Two's-Complement Hybrid Refcount Arithmetic (`lean.rs`)
-- ============================================================================

/-- 32-bit word modulus `2^32`. Every `m_rc : i32` is represented by its exact
    unsigned bit pattern `w = (rc as u32) : Nat` with `w < RC_MOD`. -/
def RC_MOD         : Nat := 0x100000000
def I32_MAX_U      : Nat := 0x7fffffff
def I32_MIN_U      : Nat := 0x80000000
/-- `LEAN_RC_INC_MAX = 0x10000` (`lean.rs:47`). -/
def RC_INC_MAX     : Nat := 0x10000
/-- `LEAN_RC_STUCK_ST = i32::MIN + LEAN_RC_INC_MAX` (`lean.rs:48`). -/
def RC_STUCK_ST    : Nat := 0x80010000
/-- `LEAN_RC_STICKY = i32::MIN + 0x1000_0000` (`lean.rs:45`). -/
def RC_STICKY      : Nat := 0x90000000
/-- `LEAN_RC_STICKY_DROP = i32::MIN + 0x2000_0000` (`lean.rs:46`). -/
def RC_STICKY_DROP : Nat := 0xa0000000
/-- Largest ST count whose negation stays strictly above `LEAN_RC_STICKY_DROP` (`object.rs:793`). -/
def ST_MAX_UNSTICKY : Nat := 0x5fffffff

/-- Disjoint classification of all 32-bit `m_rc` words. -/
inductive RcZone where
  | persistent  -- `w = 0`
  | liveSt      -- `1 <= w <= 0x7fffffff` (`rc > 0`)
  | stuckSt     -- `0x80000000 <= w <= 0x80010000` (`i32::MIN <= rc <= LEAN_RC_STUCK_ST`)
  | stickyMt    -- `0x80010001 <= w <= 0xa0000000` (`LEAN_RC_STUCK_ST < rc <= LEAN_RC_STICKY_DROP`)
  | liveMt      -- `0xa0000001 <= w <= 0xffffffff` (`LEAN_RC_STICKY_DROP < rc <= -1`)
  deriving DecidableEq, Repr

/-- Exact `lean.rs:334-366` and `object.rs:765-769` bit-level predicates on `w = rc as u32`. -/
def isPersistent (w : Nat) : Bool := w == 0
def isSt         (w : Nat) : Bool := decide (1 ≤ w ∧ w ≤ I32_MAX_U)
def isMt         (w : Nat) : Bool := decide (I32_MIN_U ≤ w ∧ w < RC_MOD)
def isUnstuckMt  (w : Nat) : Bool := decide (RC_STICKY < w ∧ w < RC_MOD)
def isNeverFreed (w : Nat) : Bool := decide (w ≤ RC_STICKY_DROP)
def isUnshared   (w : Nat) : Bool := decide ((1 ≤ w ∧ w ≤ I32_MAX_U) ∨ (I32_MIN_U ≤ w ∧ w ≤ RC_STUCK_ST))

def classifyRc (w : Nat) : RcZone :=
  if w = 0 then .persistent
  else if w ≤ I32_MAX_U then .liveSt
  else if w ≤ RC_STUCK_ST then .stuckSt
  else if w ≤ RC_STICKY_DROP then .stickyMt
  else .liveMt

/-- Exact `lean_mark_mt` count transform (`object.rs:790-798`). -/
def markMtWord (w : Nat) : Nat :=
  if I32_MIN_U ≤ w then RC_STICKY
  else if RC_MOD - w ≤ RC_STICKY_DROP then RC_STICKY
  else RC_MOD - w

/-- Exact `lean_inc_ref_n` ST wrapping addition (`lean.rs:227, 379-380`). -/
def stIncWord (w n : Nat) : Nat := (w + n) % RC_MOD

/-- **Theorem 1.1 (`rc_zone_semantics`):** Every valid 32-bit word `w < 2^32` belongs to a
    unique zone, and the runtime predicates (`isPersistent`, `isSt`, `isMt`, `isUnstuckMt`,
    `isNeverFreed`, `isUnshared`) match that zone's exact contract. -/
theorem rc_zone_semantics (w : Nat) (hw : w < RC_MOD) :
    match classifyRc w with
    | .persistent =>
        w = 0 ∧ isPersistent w = true ∧ isSt w = false ∧ isMt w = false ∧
        isUnstuckMt w = false ∧ isNeverFreed w = true ∧ isUnshared w = false
    | .liveSt =>
        1 ≤ w ∧ w ≤ I32_MAX_U ∧ isPersistent w = false ∧ isSt w = true ∧ isMt w = false ∧
        isUnstuckMt w = false ∧ isUnshared w = true
    | .stuckSt =>
        I32_MIN_U ≤ w ∧ w ≤ RC_STUCK_ST ∧ isPersistent w = false ∧ isSt w = false ∧ isMt w = true ∧
        isUnstuckMt w = false ∧ isNeverFreed w = true ∧ isUnshared w = true
    | .stickyMt =>
        RC_STUCK_ST < w ∧ w ≤ RC_STICKY_DROP ∧ isPersistent w = false ∧ isSt w = false ∧ isMt w = true ∧
        isNeverFreed w = true ∧ isUnshared w = false
    | .liveMt =>
        RC_STICKY_DROP < w ∧ w < RC_MOD ∧ isPersistent w = false ∧ isSt w = false ∧ isMt w = true ∧
        isUnstuckMt w = true ∧ isNeverFreed w = false ∧ isUnshared w = false := by
  unfold classifyRc isPersistent isSt isMt isUnstuckMt isNeverFreed isUnshared
  unfold RC_MOD I32_MAX_U I32_MIN_U RC_STUCK_ST RC_STICKY RC_STICKY_DROP at *
  by_cases h0 : w = 0
  · subst h0; simp only [↓reduceIte]; decide
  · by_cases h1 : w ≤ 0x7fffffff
    · simp only [h0, h1, ↓reduceIte]; exact ⟨by omega, trivial, by simp [h0], by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
    · by_cases h2 : w ≤ 0x80010000
      · simp only [h0, h1, h2, ↓reduceIte]; exact ⟨by omega, trivial, by simp [h0], by simp, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
      · by_cases h3 : w ≤ 0xa0000000
        · simp only [h0, h1, h2, h3, ↓reduceIte]; exact ⟨by omega, trivial, by simp [h0], by simp, by simp; omega, by simp, by simp⟩
        · simp only [h0, h1, h2, h3, ↓reduceIte]; exact ⟨by omega, hw, by simp [h0], by simp, by simp; omega, by simp; omega, by simp, by simp⟩

/-- **Theorem 1.2 (`st_inc_overflow_lands_in_stuck_st`):** Adding `1 <= n <= LEAN_RC_INC_MAX`
    to a live single-threaded count `1 <= w <= i32::MAX` wraps either into `liveSt` (no overflow)
    or STRICTLY into `stuckSt` (`[0x8000_0000, 0x8000_ffff] < RC_STUCK_ST`), where `isNeverFreed = true`,
    `isUnstuckMt = false`, and `isUnshared = true`. It can NEVER wrap into `persistent` (0) or `liveMt`. -/
theorem st_inc_overflow_lands_in_stuck_st (w n : Nat)
    (hw1 : 1 ≤ w) (hw2 : w ≤ I32_MAX_U) (hn1 : 1 ≤ n) (hn2 : n ≤ RC_INC_MAX) :
    let w' := stIncWord w n
    w' < RC_MOD ∧
    (classifyRc w' = .liveSt ∨
      (classifyRc w' = .stuckSt ∧ w' < RC_STUCK_ST ∧
       isNeverFreed w' = true ∧ isUnstuckMt w' = false ∧ isUnshared w' = true)) := by
  dsimp only [stIncWord, classifyRc, isNeverFreed, isUnstuckMt, isUnshared]
  unfold RC_MOD I32_MAX_U I32_MIN_U RC_INC_MAX RC_STUCK_ST RC_STICKY RC_STICKY_DROP at *
  have hlt : w + n < 0x100000000 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  refine ⟨hlt, ?_⟩
  have hne0 : ¬(w + n = 0) := by omega
  by_cases hov : w + n ≤ 0x7fffffff
  · left; simp only [hne0, hov, ↓reduceIte]
  · right
    have h2 : w + n ≤ 0x80010000 := by omega
    refine ⟨by simp only [hne0, hov, h2, ↓reduceIte], by omega, by simp; omega, by simp; omega, by simp; omega⟩

/-- **Theorem 1.3 (`mark_mt_encoding_exact`):** `lean_mark_mt`'s count transform (`object.rs:790-798`)
    maps every `isUnshared` word (`liveSt` or `stuckSt`) cleanly:
    - if `1 <= w <= ST_MAX_UNSTICKY` (`0x5fffffff`), `markMtWord w` is in `liveMt` with exact count
      `RC_MOD - markMtWord w = w`, `isNeverFreed = false`, `isUnstuckMt = true`, and `markMtWord 1 = 0xffffffff` (`-1`);
    - otherwise (`w > ST_MAX_UNSTICKY` or `stuckSt`), `markMtWord w = RC_STICKY` (`stickyMt`),
      with `isNeverFreed = true` and `isUnstuckMt = false`. -/
theorem mark_mt_encoding_exact (w : Nat) (hu : isUnshared w = true) :
    let m := markMtWord w
    m < RC_MOD ∧
    (if 1 ≤ w ∧ w ≤ ST_MAX_UNSTICKY then
       classifyRc m = .liveMt ∧ RC_MOD - m = w ∧
       isNeverFreed m = false ∧ isUnstuckMt m = true
     else
       m = RC_STICKY ∧ classifyRc m = .stickyMt ∧
       isNeverFreed m = true ∧ isUnstuckMt m = false) := by
  dsimp only [markMtWord, classifyRc, isNeverFreed, isUnstuckMt]
  unfold isUnshared at hu
  unfold RC_MOD I32_MAX_U I32_MIN_U RC_STUCK_ST RC_STICKY RC_STICKY_DROP ST_MAX_UNSTICKY at *
  simp only [decide_eq_true_eq] at hu
  by_cases hsmall : 1 ≤ w ∧ w ≤ 0x5fffffff
  · simp only [hsmall]
    have hnotmin : ¬(0x80000000 ≤ w) := by omega
    have hnotdrop : ¬(0x100000000 - w ≤ 0xa0000000) := by omega
    simp only [hnotmin, hnotdrop, ↓reduceIte]
    refine ⟨by omega, ?_, by omega, by simp, by simp; omega⟩
    have h1 : ¬(0x100000000 - w = 0) := by omega
    have h2 : ¬(0x100000000 - w ≤ 0x7fffffff) := by omega
    have h3 : ¬(0x100000000 - w ≤ 0x80010000) := by omega
    simp [h1, h2, h3]
  · simp only [hsmall]
    have hm : (if 0x80000000 ≤ w then 0x90000000
               else if 0x100000000 - w ≤ 0xa0000000 then 0x90000000
               else 0x100000000 - w) = 0x90000000 := by
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnotmin : ¬(0x80000000 ≤ w) := by omega
        have hdrop : 0x100000000 - w ≤ 0xa0000000 := by omega
        simp [hnotmin, hdrop]
      · simp [h1]
    rw [hm]
    refine ⟨by omega, rfl, by decide, by decide, by decide⟩

theorem mark_mt_one_is_minus_one : markMtWord 1 = 0xffffffff := by decide

/-- **Theorem 1.4 (`sticky_trapdoor_dec_margin`, `object.rs:680-683, 750-762`):**
    After `freeze_count` CASes a live MT count to `LEAN_RC_STICKY` (`0x9000_0000`), up to
    `0x1000_0000` (`2^28 = 268,435,456`) concurrent in-flight `fetch_add(1)` decrements can
    land after the CAS and the word STILL remains strictly below `LEAN_RC_STICKY_DROP`
    (`isNeverFreed = true`, never reaching `-1` or `0`). -/
theorem sticky_trapdoor_dec_margin (k : Nat) (hk : k < 0x10000000) :
    let w' := (RC_STICKY + k) % RC_MOD
    w' < RC_STICKY_DROP ∧ isNeverFreed w' = true ∧ classifyRc w' = .stickyMt := by
  dsimp only [isNeverFreed, classifyRc]
  unfold RC_MOD RC_STICKY RC_STICKY_DROP I32_MAX_U RC_STUCK_ST
  have hlt : 0x90000000 + k < 0x100000000 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  refine ⟨by omega, by simp; omega, ?_⟩
  have h1 : ¬(0x90000000 + k = 0) := by omega
  have h2 : ¬(0x90000000 + k ≤ 0x7fffffff) := by omega
  have h3 : ¬(0x90000000 + k ≤ 0x80010000) := by omega
  have h4 : 0x90000000 + k ≤ 0xa0000000 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- **Theorem 1.5 (`sticky_trapdoor_inc_margin`):**
    From `LEAN_RC_STICKY` (`0x9000_0000`), up to `0x0fff_0000 - 1` (`268,369,919`, i.e., `4094`
    simultaneous `LEAN_RC_INC_MAX` chunk increments) total concurrent in-flight `fetch_sub`
    increments can land after crossing `RC_STICKY`, and the word STILL remains strictly above
    `LEAN_RC_STUCK_ST` (`isUnshared = false`, `isNeverFreed = true`, `isUnstuckMt = false`,
    never wrapping into `stuckSt`, `liveSt`, or `persistent`). -/
theorem sticky_trapdoor_inc_margin (k : Nat) (hk : k < 0x0fff0000) :
    let w' := RC_STICKY - k
    RC_STUCK_ST < w' ∧ w' ≤ RC_STICKY ∧
    isUnshared w' = false ∧ isNeverFreed w' = true ∧ isUnstuckMt w' = false ∧
    classifyRc w' = .stickyMt := by
  dsimp only [isUnshared, isNeverFreed, isUnstuckMt, classifyRc]
  unfold RC_MOD I32_MAX_U I32_MIN_U RC_STUCK_ST RC_STICKY RC_STICKY_DROP
  refine ⟨by omega, by omega, by simp; omega, by simp; omega, by simp; omega, ?_⟩
  have h1 : ¬(0x90000000 - k = 0) := by omega
  have h2 : ¬(0x90000000 - k ≤ 0x7fffffff) := by omega
  have h3 : ¬(0x90000000 - k ≤ 0x80010000) := by omega
  have h4 : 0x90000000 - k ≤ 0xa0000000 := by omega
  simp [h1, h2, h3, h4]

-- ============================================================================
-- PART 2: C++20 Happens-Before Model & Bug R-1 Positive Control (`object.rs:959`)
-- ============================================================================

/-!
Models the exact C++20 / Rust atomic memory-ordering contract (`[atomics.fences]`,
`[intro.races]`) for checking `m_rc == -1` on a multi-threaded object before mutating
in place or deallocating:
- Thread B performs `readPayload` (non-atomic read of array elements / header), then
  `dropRef` (`fetch_add(1, AcqRel)` on `m_rc`, moving `-2 -> -1`).
- Thread A observes `m_rc == -1` via `loadRc` (`Relaxed` in `lean_internal_get_rc`),
  optionally executes `acqFence` (`fence(Ordering::Acquire)`), and then performs
  `mutateOrFree` (in-place write or `alloc::dealloc`).

In C++20:
- A `Release`/`AcqRel` write `W` synchronizes-with (`sw`) an `Acquire`/`AcqRel` read `R` that
  reads from `W` (or its release sequence).
- A `Release`/`AcqRel` write `W` synchronizes-with (`sw`) an `Acquire` fence `F` if `W` is
  read by an atomic read `R` (even `Relaxed`!) sequenced-before `F`.
- `hb` (happens-before) is the transitive closure of `sb ∪ sw`.
- A non-atomic read `readPayload` and conflicting non-atomic write/free `mutateOrFree` on the
  same object are **data-race-free** iff `hb readPayload mutateOrFree`.
-/

inductive MemOrd where
  | nonAtomic | relaxed | acquire | release | acqRel
  deriving DecidableEq, Repr

inductive Event where
  | readPayload    -- Thread B: non-atomic read of array elements / size
  | dropRef        -- Thread B: `fetch_add(1, AcqRel)` (`m_rc: -2 -> -1`)
  | loadRc         -- Thread A: `lean_internal_get_rc(a)` (`load(Relaxed)` reading `-1`)
  | acqFence       -- Thread A: `fence(Ordering::Acquire)` (present in `Obj::make_mut`, MISSING in `lean_array_push` L959!)
  | mutateOrFree   -- Thread A: in-place element write / `m_size += 1` / `alloc::dealloc(a)`
  deriving DecidableEq, Repr

/-- Sequenced-before (`sb`) in the buggy `lean_array_push` (`object.rs:959`):
    no `acqFence` event occurs between `loadRc` and `mutateOrFree`. -/
def sbBuggy : Event → Event → Prop
  | .readPayload, .dropRef => True
  | .loadRc, .mutateOrFree => True
  | _, _ => False

/-- Sequenced-before (`sb`) in `Obj::make_mut` (`obj.rs:236`) and fixed `lean_array_push`:
    `loadRc` -> `acqFence` -> `mutateOrFree`. -/
def sbFixed : Event → Event → Prop
  | .readPayload, .dropRef => True
  | .loadRc, .acqFence => True
  | .acqFence, .mutateOrFree => True
  | _, _ => False

/-- Reads-from (`rf`) on `m_rc`: Thread A's `loadRc` reads the `-1` written by Thread B's `dropRef`. -/
def rfRc : Event → Event → Prop
  | .dropRef, .loadRc => True
  | _, _ => False

/-- C++20 `synchronizes-with` (`sw`) for atomic operations & fences when `dropRef` is `AcqRel`,
    `loadRc` is `Relaxed`, and `acqFence` is `Acquire` (if sequenced after `loadRc`). -/
def sw (sb : Event → Event → Prop) (e1 e2 : Event) : Prop :=
  -- Direct release-write -> acquire-read (impossible here since `loadRc` is `Relaxed`), OR
  -- Release-write `e1` read-by atomic load `r` sequenced-before Acquire fence `e2`.
  e1 = .dropRef ∧ e2 = .acqFence ∧ ∃ r, rfRc e1 r ∧ sb r e2

/-- Happens-before (`hb`): transitive closure of `sb ∪ sw`. -/
inductive Hb (sb : Event → Event → Prop) : Event → Event → Prop where
  | of_sb {a b} : sb a b → Hb sb a b
  | of_sw {a b} : sw sb a b → Hb sb a b
  | trans {a b c} : Hb sb a b → Hb sb b c → Hb sb a c

/-- **Positive Control — Bug R-1 (`bug_r1_array_push_mt_unique_data_race`, `object.rs:959`):**
    Without `fence(Ordering::Acquire)` between `lean_internal_get_rc(a) == -1` (`Relaxed`) and
    in-place mutation / `dealloc`, there is **NO C++20 happens-before edge** from Thread B's
    `readPayload` to Thread A's `mutateOrFree` — formally demonstrating the ARM64/C++20 data race. -/
private def isThreadBEvent : Event → Bool
  | .readPayload | .dropRef => true
  | .loadRc | .acqFence | .mutateOrFree => false

theorem bug_r1_array_push_mt_unique_data_race :
    ¬ Hb sbBuggy .readPayload .mutateOrFree := by
  have hpres : ∀ a b, Hb sbBuggy a b → isThreadBEvent a = true → isThreadBEvent b = true := by
    intro a b h
    induction h with
    | of_sb hsb =>
      rename_i a' b'
      intro ha
      cases a' <;> cases b' <;> simp [sbBuggy, isThreadBEvent] at hsb ha ⊢
    | of_sw hsw =>
      rcases hsw with ⟨rfl, rfl, r, hrf, hsb⟩
      cases r <;> simp [rfRc, sbBuggy] at hrf hsb
    | trans _ _ ih1 ih2 =>
      intro ha; exact ih2 (ih1 ha)
  intro hhb
  have := hpres .readPayload .mutateOrFree hhb rfl
  cases this

/-- **Theorem 2.1 (`fixed_mt_unique_acquire_fence_hb`, `obj.rs:236` & fixed `object.rs:959`):**
    Inserting `fence(Ordering::Acquire)` after observing `m_rc == -1` establishes a C++20
    `synchronizes-with` edge `dropRef --sw--> acqFence`, and therefore a full `happens-before`
    edge `readPayload --hb--> mutateOrFree`, eliminating the data race on ARM64 and all weak
    memory models. -/
theorem fixed_mt_unique_acquire_fence_hb :
    Hb sbFixed .readPayload .mutateOrFree := by
  have h1 : Hb sbFixed .readPayload .dropRef := .of_sb trivial
  have h2 : Hb sbFixed .dropRef .acqFence := .of_sw ⟨rfl, rfl, .loadRc, trivial, trivial⟩
  have h3 : Hb sbFixed .acqFence .mutateOrFree := .of_sb trivial
  exact .trans h1 (.trans h2 h3)

-- ============================================================================
-- PART 3: Parametric Hybrid ST/MT/Persistent/Sticky Object Graph + `make_mut`
-- ============================================================================

abbrev ObjId := Nat
abbrev ThreadId := Nat
abbrev RefId := Nat

/-- Abstract lifecycle state of a heap object `o : ObjId`. -/
inductive ObjMode where
  | unalloc
  | st (owner : ThreadId) (rc : Nat)
  | mt (rc : Nat)
  | persistent
  | sticky
  | freed
  deriving DecidableEq, Repr

def ObjMode.isLive : ObjMode → Bool
  | .st _ _ | .mt _ | .persistent | .sticky => true
  | .unalloc | .freed => false

def ObjMode.isSharedSafe : ObjMode → Bool
  | .mt _ | .persistent | .sticky => true
  | .unalloc | .st _ _ | .freed => false

def ObjMode.isCounted : ObjMode → Bool
  | .st _ _ | .mt _ => true
  | _ => false

/-- A heap object's state: lifecycle mode + immutable object-pointer fields. -/
structure HeapObj where
  mode     : ObjMode
  children : List ObjId
  deriving DecidableEq, Repr

/-- A mutable reference cell (`LeanRef`, `object.rs:1288-1484`). -/
structure RefCell where
  allocated : Bool
  isMtRef   : Bool           -- `ref_maybe_mt`: MT or persistent ref cell
  val       : Option ObjId   -- `None` while taken out via `mt_take` / `lean_st_ref_take`
  owner     : ThreadId       -- owning thread when `!isMtRef`
  deriving DecidableEq, Repr

/-- Global parametric heap + threads + ref cells state.
    `activeObjs`, `activeThreads`, `activeRefs` are duplicate-free finite active-ID sets
    (unbounded size, arbitrary `Nat` IDs) so exact reference sums are well-defined. -/
structure GraphState where
  objs          : ObjId → HeapObj
  handles       : ThreadId → ObjId → Nat    -- owned handles held by thread `t` to object `o`
  refs          : RefId → RefCell
  activeObjs    : List ObjId
  activeThreads : List ThreadId
  activeRefs    : List RefId

def initObj : HeapObj := { mode := .unalloc, children := [] }
def initRef : RefCell := { allocated := false, isMtRef := false, val := none, owner := 0 }

def initGraphState (threads : List ThreadId) : GraphState :=
  { objs          := fun _ => initObj
    handles       := fun _ _ => 0
    refs          := fun _ => initRef
    activeObjs    := []
    activeThreads := threads
    activeRefs    := [] }

-- Exact reference-counting helpers (finite sums over active IDs).

def listSum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

theorem listSum_nil : listSum [] = 0 := rfl

theorem listSum_foldl_shift (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + listSum xs := by
  induction xs generalizing acc with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.foldl_cons, listSum]
    rw [ih (acc + x), ih (0 + x)]; omega

theorem listSum_cons (x : Nat) (xs : List Nat) :
    listSum (x :: xs) = x + listSum xs := by
  unfold listSum; simp only [List.foldl_cons, Nat.zero_add]; exact listSum_foldl_shift xs x

theorem listSum_map_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem listSum_map_zero {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : listSum (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSum_cons, h a (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem listSum_map_le_mem {α : Type} {xs : List α} {f : α → Nat} {a : α}
    (hmem : a ∈ xs) : f a ≤ listSum (xs.map f) := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.map_cons, listSum_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · have := ih hrest; omega

theorem listSum_map_single {α : Type} [DecidableEq α] {xs : List α} {f g : α → Nat} {k : α}
    (hnd : xs.Nodup) (hmem : k ∈ xs) (hother : ∀ x ∈ xs, x ≠ k → f x = g x) :
    listSum (xs.map f) + g k = listSum (xs.map g) + f k := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    have ⟨hx_nr, hnd_r⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, listSum_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have heq : listSum (rest.map f) = listSum (rest.map g) :=
        listSum_map_congr (fun y hy => hother y (List.mem_cons_of_mem _ hy) (fun h => hx_nr (h ▸ hy)))
      omega
    · have hxk : x ≠ k := fun h => hx_nr (h ▸ hrest)
      have hfx := hother x (List.mem_cons_self ..) hxk
      have ihr := ih hnd_r hrest (fun y hy hne => hother y (List.mem_cons_of_mem _ hy) hne)
      omega

theorem listSum_map_eq_zero_iff {α : Type} {xs : List α} {f : α → Nat} :
    listSum (xs.map f) = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp [listSum]
  | cons a rest ih =>
    simp only [List.map_cons, listSum_cons, Nat.add_eq_zero_iff, List.mem_cons]
    constructor
    · intro ⟨ha, hr⟩ x hx
      rcases hx with rfl | hrest
      · exact ha
      · exact ih.mp hr x hrest
    · intro h
      exact ⟨h a (Or.inl rfl), ih.mpr (fun x hx => h x (Or.inr hx))⟩

/-- Count occurrences of `o` in a child list `cs`. -/
def countIn (o : ObjId) (cs : List ObjId) : Nat :=
  (cs.filter (· == o)).length

theorem countIn_nil (o : ObjId) : countIn o [] = 0 := rfl

theorem countIn_cons (o x : ObjId) (cs : List ObjId) :
    countIn o (x :: cs) = (if x = o then 1 else 0) + countIn o cs := by
  unfold countIn
  by_cases h : x = o
  · subst h; simp [Nat.add_comm]
  · simp [h]

theorem countIn_pos_iff (o : ObjId) (cs : List ObjId) :
    0 < countIn o cs ↔ o ∈ cs := by
  induction cs with
  | nil => simp [countIn]
  | cons x rest ih =>
    rw [countIn_cons, List.mem_cons]
    by_cases h : x = o
    · subst h; simp only [↓reduceIte, true_or, iff_true]; omega
    · simp [h, ih, Ne.symm h]

theorem countIn_eq_zero_iff (o : ObjId) (cs : List ObjId) :
    countIn o cs = 0 ↔ o ∉ cs := by
  constructor
  · intro h hm; have := (countIn_pos_iff o cs).mpr hm; omega
  · intro hnm
    cases hc : countIn o cs with
    | zero => rfl
    | succ k => exact absurd ((countIn_pos_iff o cs).mp (by omega)) hnm

/-- Total owned references from all active threads to object `o`. -/
def threadRefs (s : GraphState) (o : ObjId) : Nat :=
  listSum (s.activeThreads.map (fun t => s.handles t o))

/-- Total owned references from all active live heap objects' child slots to `o`. -/
def objChildRefs (s : GraphState) (o : ObjId) : Nat :=
  listSum (s.activeObjs.map (fun p => if (s.objs p).mode.isLive then countIn o (s.objs p).children else 0))

/-- Total owned references from all active allocated ref cells to `o`. -/
def refCellRefs (s : GraphState) (o : ObjId) : Nat :=
  listSum (s.activeRefs.map (fun r => if (s.refs r).allocated && (s.refs r).val == some o then 1 else 0))

/-- Exact total live reference count of `o` across the entire runtime. -/
def totalRefs (s : GraphState) (o : ObjId) : Nat :=
  threadRefs s o + objChildRefs s o + refCellRefs s o

-- ============================================================================
-- Graph Invariant & Inductive Transitions
-- ============================================================================

/-- Global memory-safety invariant for the hybrid ST/MT/Persistent/Sticky runtime. -/
structure GraphInv (s : GraphState) : Prop where
  threads_nodup  : s.activeThreads.Nodup
  objs_nodup     : s.activeObjs.Nodup
  refs_nodup     : s.activeRefs.Nodup
  -- Active sets cover all non-default entries.
  live_obj_mem   : ∀ o, (s.objs o).mode.isLive = true → o ∈ s.activeObjs
  unalloc_empty  : ∀ o, (s.objs o).mode = .unalloc → (s.objs o).children = []
  freed_empty    : ∀ o, (s.objs o).mode = .freed → (s.objs o).children = []
  handle_thread  : ∀ t o, 0 < s.handles t o → t ∈ s.activeThreads
  alloc_ref_mem  : ∀ r, (s.refs r).allocated = true → r ∈ s.activeRefs
  -- No dangling pointers anywhere (threads, heap children, ref cells).
  handle_live    : ∀ t o, 0 < s.handles t o → (s.objs o).mode.isLive = true
  child_live     : ∀ p c, (s.objs p).mode.isLive = true → c ∈ (s.objs p).children →
                     (s.objs c).mode.isLive = true
  ref_val_live   : ∀ r o, (s.refs r).allocated = true → (s.refs r).val = some o →
                     (s.objs o).mode.isLive = true
  -- Exact reference-count accounting for every counted (`st` or `mt`) object.
  st_rc_exact    : ∀ o owner rc, (s.objs o).mode = .st owner rc →
                     0 < rc ∧ rc = totalRefs s o
  mt_rc_exact    : ∀ o rc, (s.objs o).mode = .mt rc →
                     0 < rc ∧ rc = totalRefs s o
  -- ST thread-locality: only `owner` holds handles to an ST object, no ST object points to
  -- another thread's ST object, and no non-owner or MT ref cell holds an ST object.
  st_owner_only  : ∀ o owner rc t, (s.objs o).mode = .st owner rc →
                     0 < s.handles t o → t = owner
  st_child_owner : ∀ p owner rc c own_c rc_c, (s.objs p).mode = .st owner rc →
                     c ∈ (s.objs p).children → (s.objs c).mode = .st own_c rc_c →
                     own_c = owner
  st_ref_owner   : ∀ r o owner rc, (s.refs r).allocated = true → (s.refs r).val = some o →
                     (s.objs o).mode = .st owner rc →
                     (s.refs r).isMtRef = false ∧ (s.refs r).owner = owner
  -- MT/Persistent/Sticky closedness: no shared-safe object ever points to an ST (or dead) child.
  mt_closed      : ∀ p c, (s.objs p).mode.isSharedSafe = true → c ∈ (s.objs p).children →
                     (s.objs c).mode.isSharedSafe = true

/-- **Fundamental Exclusivity Lemma (`exclusive_means_sole_handle`):**
    If thread `t` holds a handle to a counted object `o` whose reference count is `1`
    (either `st owner 1` OR `mt 1`, i.e., `rc = +1` or `rc = -1`!), then:
    1. `s.handles t o = 1` and NO other thread `t' ≠ t` holds any handle to `o`;
    2. NO live heap object has `o` as a child (`objChildRefs s o = 0`);
    3. NO allocated ref cell holds `o` (`refCellRefs s o = 0`).
    This is the exact formal justification for BOTH `Obj::make_mut` (`obj.rs:225-249`, `rc = 1`
    and `rc = -1`) and `lean_array_push` (`object.rs:953-977`, after adding the Acquire fence)! -/
theorem exclusive_means_sole_handle {s : GraphState} (I : GraphInv s) {t : ThreadId} {o : ObjId}
    (ht : 0 < s.handles t o)
    (h1 : (∃ owner, (s.objs o).mode = .st owner 1) ∨ (s.objs o).mode = .mt 1) :
    s.handles t o = 1 ∧
    (∀ t', t' ≠ t → s.handles t' o = 0) ∧
    (∀ p, (s.objs p).mode.isLive = true → o ∉ (s.objs p).children) ∧
    (∀ r, (s.refs r).allocated = true → (s.refs r).val ≠ some o) := by
  have htot : totalRefs s o = 1 := by
    rcases h1 with ⟨owner, hst⟩ | hmt
    · exact (I.st_rc_exact o owner 1 hst).2.symm
    · exact (I.mt_rc_exact o 1 hmt).2.symm
  have ht_mem : t ∈ s.activeThreads := I.handle_thread t o ht
  have hle : s.handles t o ≤ threadRefs s o :=
    listSum_map_le_mem (f := fun t' => s.handles t' o) ht_mem
  unfold totalRefs at htot
  have hto_eq : s.handles t o = 1 := by omega
  have htr_eq : threadRefs s o = 1 := by omega
  have hoc_zero : objChildRefs s o = 0 := by omega
  have hrc_zero : refCellRefs s o = 0 := by omega
  refine ⟨hto_eq, ?_, ?_, ?_⟩
  · intro t' hne
    by_cases hpos : 0 < s.handles t' o
    · have ht'_mem : t' ∈ s.activeThreads := I.handle_thread t' o hpos
      -- Remove `t` from sum by swapping `handles t` to `0`
      let g : ThreadId → Nat := fun x => if x = t then 0 else s.handles x o
      have hswap := listSum_map_single (f := fun x => s.handles x o) (g := g)
        I.threads_nodup ht_mem (fun x _ hx => by simp [g, hx])
      simp only [g, ↓reduceIte] at hswap
      have hg_ge : g t' ≤ listSum (s.activeThreads.map g) := listSum_map_le_mem ht'_mem
      simp only [g, hne, ↓reduceIte] at hg_ge
      unfold threadRefs at htr_eq
      omega
    · omega
  · intro p hp hmem
    have hp_mem : p ∈ s.activeObjs := I.live_obj_mem p hp
    have h0 := (listSum_map_eq_zero_iff.mp hoc_zero) p hp_mem
    simp only [hp, ↓reduceIte] at h0
    exact ((countIn_eq_zero_iff o (s.objs p).children).mp h0) hmem
  · intro r hr hval
    have hr_mem : r ∈ s.activeRefs := I.alloc_ref_mem r hr
    have h0 := (listSum_map_eq_zero_iff.mp hrc_zero) r hr_mem
    simp [hr, hval] at h0

-- ============================================================================
-- Transitions of the Hybrid Refcount + `make_mut` + MT-Ref Machine
-- ============================================================================

/-- Increment a thread's owned handle (`lean_inc_ref`). -/
def gsInc (t : ThreadId) (o : ObjId) (s : GraphState) : GraphState :=
  { s with
    objs := upd s.objs o
      (match (s.objs o).mode with
       | .st owner rc => { s.objs o with mode := .st owner (rc + 1) }
       | .mt rc       => { s.objs o with mode := .mt (rc + 1) }
       | _            => s.objs o)
    handles := upd2 s.handles t o (s.handles t o + 1) }

/-- Decrement a non-last handle (`lean_dec_ref` when `rc > 1`, or no-op on persistent/sticky). -/
def gsDecNonLast (t : ThreadId) (o : ObjId) (s : GraphState) : GraphState :=
  { s with
    objs := upd s.objs o
      (match (s.objs o).mode with
       | .st owner rc => { s.objs o with mode := .st owner (rc - 1) }
       | .mt rc       => { s.objs o with mode := .mt (rc - 1) }
       | _            => s.objs o)
    handles := upd2 s.handles t o (s.handles t o - 1) }

/-- Drop the LAST handle (`rc = 1` on ST or MT) of a leaf/object: frees `o` and moves each
    child slot's owned reference onto thread `t` (modeling `lean_del_core` / `dec_todo`). -/
def gsDecLastFree (t : ThreadId) (o : ObjId) (s : GraphState) : GraphState :=
  let cs := (s.objs o).children
  { s with
    objs := upd s.objs o { mode := .freed, children := [] }
    handles := fun t' x =>
      if t' = t then
        (if x = o then s.handles t o - 1 else s.handles t x) + countIn x cs
      else s.handles t' x }

/-- Allocate a fresh ST object `o` on thread `t` (`lean_alloc_ctor` / `lean_alloc_array`)
    taking `cs` (one owned handle per occurrence of each child in `cs` transferred from `t`
    into `o`'s child slots, and returning 1 handle to `o`). -/
def gsAllocSt (t : ThreadId) (o : ObjId) (cs : List ObjId) (s : GraphState) : GraphState :=
  { s with
    objs := upd s.objs o { mode := .st t 1, children := cs }
    handles := fun t' x =>
      if t' = t then
        if x = o then 1 else s.handles t x - countIn x cs
      else s.handles t' x
    activeObjs := if o ∈ s.activeObjs then s.activeObjs else o :: s.activeObjs }

/-- Mark a closed set `S` of `t`-owned ST objects multi-threaded (`lean_mark_mt` / `Shared::new`).
    Because `lean_mark_mt` traverses the full ST subgraph reachable from `root`, every child of
    every `o ∈ S` is either already shared-safe or also in `S`! -/
def gsMarkMtSet (inSet : ObjId → Bool) (s : GraphState) : GraphState :=
  { s with
    objs := fun o =>
      if inSet o then
        match (s.objs o).mode with
        | .st _ rc => { s.objs o with mode := .mt rc }
        | _        => s.objs o
      else s.objs o }

/-- Freeze a live MT object to `sticky` (`freeze_shared` / `freeze_persistent`, `object.rs:691-762`). -/
def gsFreezeSticky (o : ObjId) (s : GraphState) : GraphState :=
  { s with objs := upd s.objs o { s.objs o with mode := .sticky } }

/-- Mark a closed set `S` of `t`-owned ST objects `persistent` (`lean_mark_persistent` / `freeze_persistent`). -/
def gsMarkPersistentSet (inSet : ObjId → Bool) (s : GraphState) : GraphState :=
  { s with
    objs := fun o =>
      if inSet o then
        match (s.objs o).mode with
        | .st _ _ => { s.objs o with mode := .persistent }
        | _       => s.objs o
      else s.objs o }

/-- Cross-thread handle handoff (`Shared::clone` / `Persistent::copy` / task closure):
    thread `t1` gives one owned reference to a shared-safe (`mt` / `persistent` / `sticky`)
    object `o` to thread `t2`. -/
def gsSendShared (t1 t2 : ThreadId) (o : ObjId) (s : GraphState) : GraphState :=
  { s with
    handles := fun t x =>
      if x = o then
        if t = t1 then s.handles t1 o - 1
        else if t = t2 then s.handles t2 o + 1
        else s.handles t o
      else s.handles t x }

/-- **`Obj::make_mut` exclusive MT-to-ST demotion (`engines/lean-obj/src/obj.rs:232-240`):**
    When thread `t` holds a handle to an MT object with `rc = 1` (`m_rc == -1`), after the
    Acquire fence (`fixed_mt_unique_acquire_fence_hb`), `make_mut` demotes `o` from `.mt 1`
    back to `.st t 1` in place! -/
def gsMakeMutDemoteMt (t : ThreadId) (o : ObjId) (s : GraphState) : GraphState :=
  { s with objs := upd s.objs o { s.objs o with mode := .st t 1 } }

/-- **`Obj::make_mut` / `lean_array_push` in-place child update on an exclusive object `o`:**
    Replaces `o`'s children `oldCs` with `newCs` (transferring `oldCs` back to `t` and taking
    `newCs` from `t`), keeping `o` in place. When `o` is `.mt 1` (`lean_array_push` FR53),
    `newCs` must all be shared-safe (`lean_mark_mt(v)` ran first at `object.rs:966`). -/
def gsUpdateExclusiveChildren (t : ThreadId) (o : ObjId) (newCs : List ObjId) (s : GraphState) : GraphState :=
  let oldCs := (s.objs o).children
  { s with
    objs := upd s.objs o { s.objs o with children := newCs }
    handles := fun t' x =>
      if t' = t then s.handles t x + countIn x oldCs - countIn x newCs
      else s.handles t' x }

/-- `lean_st_ref_take` on an allocated ref cell `r`: moves `some v` from `r` to thread `t`. -/
def gsRefTake (t : ThreadId) (r : RefId) (v : ObjId) (s : GraphState) : GraphState :=
  { s with
    refs := upd s.refs r { s.refs r with val := none }
    handles := upd2 s.handles t v (s.handles t v + 1) }

/-- `lean_st_ref_put` on an allocated ref cell `r` (replacing `old : Option ObjId` with `v`):
    transfers `v` from thread `t` into `r`, and returns any displaced `old` to thread `t`
    (for `lean_dec(old)`). When `r.isMtRef`, `v` is shared-safe (`lean_mark_mt(a)` at `object.rs:1428`). -/
def gsRefPut (t : ThreadId) (r : RefId) (v : ObjId) (s : GraphState) : GraphState :=
  let old := (s.refs r).val
  { s with
    refs := upd s.refs r { s.refs r with val := some v }
    handles := fun t' x =>
      if t' = t then
        (s.handles t x + (if old = some x then 1 else 0)) - (if x = v then 1 else 0)
      else s.handles t' x }

/-- Single step of the hybrid ST/MT/Persistent/Sticky runtime. -/
inductive GraphStep : GraphState → GraphState → Prop where
  | inc (t o : Nat) {s}
      (ht : 0 < s.handles t o) :
      GraphStep s (gsInc t o s)
  | decNonLast (t o : Nat) {s}
      (ht : 0 < s.handles t o)
      (hnot1 : (∀ owner, (s.objs o).mode ≠ .st owner 1) ∧ (s.objs o).mode ≠ .mt 1) :
      GraphStep s (gsDecNonLast t o s)
  | decLastFree (t o : Nat) {s}
      (ht : 0 < s.handles t o)
      (h1 : (∃ owner, (s.objs o).mode = .st owner 1) ∨ (s.objs o).mode = .mt 1) :
      GraphStep s (gsDecLastFree t o s)
  | allocSt (t o : Nat) (cs : List ObjId) {s}
      (ht_mem : t ∈ s.activeThreads)
      (ho : (s.objs o).mode = .unalloc)
      (hcs : ∀ c, countIn c cs ≤ s.handles t c) :
      GraphStep s (gsAllocSt t o cs s)
  | markMtSet (t : ThreadId) (inSet : ObjId → Bool) {s}
      -- Every object in `inSet` is ST owned by `t`, and `inSet` is closed under ST children.
      (h_st : ∀ o, inSet o = true → ∃ rc, (s.objs o).mode = .st t rc)
      (h_closed : ∀ p c, inSet p = true → c ∈ (s.objs p).children →
        inSet c = true ∨ (s.objs c).mode.isSharedSafe = true) :
      GraphStep s (gsMarkMtSet inSet s)
  | freezeSticky (o rc : Nat) {s}
      (hmt : (s.objs o).mode = .mt rc) :
      GraphStep s (gsFreezeSticky o s)
  | markPersistentSet (t : ThreadId) (inSet : ObjId → Bool) {s}
      (h_st : ∀ o, inSet o = true → ∃ rc, (s.objs o).mode = .st t rc)
      (h_closed : ∀ p c, inSet p = true → c ∈ (s.objs p).children →
        inSet c = true ∨ (s.objs c).mode.isSharedSafe = true) :
      GraphStep s (gsMarkPersistentSet inSet s)
  | sendShared (t1 t2 o : Nat) {s}
      (hne : t1 ≠ t2)
      (ht2_mem : t2 ∈ s.activeThreads)
      (ht1 : 0 < s.handles t1 o)
      (hshared : (s.objs o).mode.isSharedSafe = true) :
      GraphStep s (gsSendShared t1 t2 o s)
  | makeMutDemoteMt (t o : Nat) {s}
      (ht : 0 < s.handles t o)
      (hmt1 : (s.objs o).mode = .mt 1) :
      GraphStep s (gsMakeMutDemoteMt t o s)
  | updateExclusive (t o : Nat) (newCs : List ObjId) {s}
      (ht : 0 < s.handles t o)
      (h1 : (∃ owner, (s.objs o).mode = .st owner 1) ∨ (s.objs o).mode = .mt 1)
      (h_no_self : o ∉ newCs)
      (h_avail : ∀ x, countIn x newCs ≤ s.handles t x + countIn x (s.objs o).children)
      (h_mt_ok : (s.objs o).mode = .mt 1 → ∀ c ∈ newCs, (s.objs c).mode.isSharedSafe = true) :
      GraphStep s (gsUpdateExclusiveChildren t o newCs s)
  | refTake (t r v : Nat) {s}
      (ht_mem : t ∈ s.activeThreads)
      (hr : (s.refs r).allocated = true)
      (hval : (s.refs r).val = some v)
      (hown : (s.refs r).isMtRef = false → (s.refs r).owner = t) :
      GraphStep s (gsRefTake t r v s)
  | refPut (t r v : Nat) {s}
      (hr : (s.refs r).allocated = true)
      (hv : 0 < s.handles t v)
      (hown : (s.refs r).isMtRef = false → (s.refs r).owner = t)
      (hmt_ok : (s.refs r).isMtRef = true → (s.objs v).mode.isSharedSafe = true) :
      GraphStep s (gsRefPut t r v s)

inductive GraphReach (threads : List ThreadId) : GraphState → Prop where
  | init : GraphReach threads (initGraphState threads)
  | step {s s'} : GraphReach threads s → GraphStep s s' → GraphReach threads s'

-- ============================================================================
-- Helper lemmas for `GraphInv` preservation
-- ============================================================================

private theorem graphInv_init {threads : List ThreadId} (hnd : threads.Nodup) :
    GraphInv (initGraphState threads) where
  threads_nodup := hnd
  objs_nodup := List.nodup_nil
  refs_nodup := List.nodup_nil
  live_obj_mem := fun _ h => by simp [initGraphState, initObj, ObjMode.isLive] at h
  unalloc_empty := fun _ _ => rfl
  freed_empty := fun _ h => by simp [initGraphState, initObj] at h
  handle_thread := fun _ _ h => by simp [initGraphState] at h
  alloc_ref_mem := fun _ h => by simp [initGraphState, initRef] at h
  handle_live := fun _ _ h => by simp [initGraphState] at h
  child_live := fun _ _ h => by simp [initGraphState, initObj, ObjMode.isLive] at h
  ref_val_live := fun _ _ h => by simp [initGraphState, initRef] at h
  st_rc_exact := fun _ _ _ h => by simp [initGraphState, initObj] at h
  mt_rc_exact := fun _ _ h => by simp [initGraphState, initObj] at h
  st_owner_only := fun _ _ _ _ h => by simp [initGraphState, initObj] at h
  st_child_owner := fun _ _ _ _ _ _ h => by simp [initGraphState, initObj] at h
  st_ref_owner := fun _ _ _ _ h => by simp [initGraphState, initRef] at h
  mt_closed := fun _ _ h => by simp [initGraphState, initObj, ObjMode.isSharedSafe] at h

private theorem threadRefs_upd2_inc {s s' : GraphState} (I : GraphInv s) {t : ThreadId} {o : ObjId}
    (ht : t ∈ s.activeThreads)
    (hact : s'.activeThreads = s.activeThreads)
    (hh : s'.handles = upd2 s.handles t o (s.handles t o + 1)) :
    ∀ x, threadRefs s' x = threadRefs s x + (if x = o then 1 else 0) := by
  intro x
  unfold threadRefs; rw [hact, hh]
  by_cases hx : x = o
  · subst hx
    have hsw := listSum_map_single (f := fun t' => upd2 s.handles t x (s.handles t x + 1) t' x)
      (g := fun t' => s.handles t' x) I.threads_nodup ht
      (fun t' _ hne => upd2_other _ _ _ _ _ _ (Or.inl hne))
    simp only [upd2_same] at hsw; simp only [↓reduceIte]
    have hsw' : listSum (List.map (fun t' => upd2 s.handles t x (s.handles t x + 1) t' x) s.activeThreads) + s.handles t x =
                (listSum (List.map (fun t' => s.handles t' x) s.activeThreads) + 1) + s.handles t x := by
      rw [hsw]; ac_rfl
    exact Nat.add_right_cancel hsw'
  · simp only [hx, ↓reduceIte, Nat.add_zero]
    exact listSum_map_congr (fun t' _ => upd2_other _ _ _ _ _ _ (Or.inr hx))

private theorem threadRefs_upd2_dec {s s' : GraphState} (I : GraphInv s) {t : ThreadId} {o : ObjId}
    (ht : t ∈ s.activeThreads) (hpos : 0 < s.handles t o)
    (hact : s'.activeThreads = s.activeThreads)
    (hh : s'.handles = upd2 s.handles t o (s.handles t o - 1)) :
    ∀ x, threadRefs s' x + (if x = o then 1 else 0) = threadRefs s x := by
  intro x
  unfold threadRefs; rw [hact, hh]
  by_cases hx : x = o
  · subst hx
    have hsw := listSum_map_single (f := fun t' => upd2 s.handles t x (s.handles t x - 1) t' x)
      (g := fun t' => s.handles t' x) I.threads_nodup ht
      (fun t' _ hne => upd2_other _ _ _ _ _ _ (Or.inl hne))
    simp only [upd2_same] at hsw; simp only [↓reduceIte]
    have hsub : s.handles t x = (s.handles t x - 1) + 1 := by omega
    have hsw' : (listSum (List.map (fun t' => upd2 s.handles t x (s.handles t x - 1) t' x) s.activeThreads) + 1) + (s.handles t x - 1) =
                listSum (List.map (fun t' => s.handles t' x) s.activeThreads) + (s.handles t x - 1) := by
      calc (listSum (List.map (fun t' => upd2 s.handles t x (s.handles t x - 1) t' x) s.activeThreads) + 1) + (s.handles t x - 1)
          = listSum (List.map (fun t' => upd2 s.handles t x (s.handles t x - 1) t' x) s.activeThreads) + ((s.handles t x - 1) + 1) := by ac_rfl
        _ = listSum (List.map (fun t' => upd2 s.handles t x (s.handles t x - 1) t' x) s.activeThreads) + s.handles t x := by rw [← hsub]
        _ = listSum (List.map (fun t' => s.handles t' x) s.activeThreads) + (s.handles t x - 1) := hsw
    exact Nat.add_right_cancel hsw'
  · simp only [hx, ↓reduceIte, Nat.add_zero]
    exact listSum_map_congr (fun t' _ => upd2_other _ _ _ _ _ _ (Or.inr hx))

private theorem graphInv_inc {s : GraphState} (I : GraphInv s) {t o} (ht : 0 < s.handles t o) :
    GraphInv (gsInc t o s) := by
  have ht_mem : t ∈ s.activeThreads := I.handle_thread t o ht
  have ho_live : (s.objs o).mode.isLive = true := I.handle_live t o ht
  have hlive_eq : ∀ x, ((gsInc t o s).objs x).mode.isLive = (s.objs x).mode.isLive := by
    intro x; unfold gsInc; dsimp only
    by_cases hx : x = o
    · subst hx; simp only [upd_same]; cases hm : (s.objs x).mode <;> simp [hm, ObjMode.isLive]
    · simp [upd_other _ _ _ _ hx]
  have hsh_eq : ∀ x, ((gsInc t o s).objs x).mode.isSharedSafe = (s.objs x).mode.isSharedSafe := by
    intro x; unfold gsInc; dsimp only
    by_cases hx : x = o
    · subst hx; simp only [upd_same]; cases hm : (s.objs x).mode <;> simp [hm, ObjMode.isSharedSafe]
    · simp [upd_other _ _ _ _ hx]
  have hcs_eq : ∀ x, ((gsInc t o s).objs x).children = (s.objs x).children := by
    intro x; unfold gsInc; dsimp only
    by_cases hx : x = o
    · subst hx; simp only [upd_same]; cases (s.objs x).mode <;> rfl
    · simp [upd_other _ _ _ _ hx]
  have htr := threadRefs_upd2_inc (s' := gsInc t o s) I ht_mem rfl rfl
  have hoc : ∀ x, objChildRefs (gsInc t o s) x = objChildRefs s x := fun x =>
    listSum_map_congr (fun p _ => by rw [hlive_eq p, hcs_eq p])
  have hrc : ∀ x, refCellRefs (gsInc t o s) x = refCellRefs s x := fun _ => rfl
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hlive_eq x])
      unalloc_empty := fun x hx => by
        rw [hcs_eq]; apply I.unalloc_empty
        by_cases hxo : x = o
        · subst hxo; simp only [gsInc, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm] at hx ho_live ⊢
        · simp only [gsInc, upd_other _ _ _ _ hxo] at hx; exact hx
      freed_empty := fun x hx => by
        rw [hcs_eq]; apply I.freed_empty
        by_cases hxo : x = o
        · subst hxo; simp only [gsInc, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm] at hx ho_live ⊢
        · simp only [gsInc, upd_other _ _ _ _ hxo] at hx; exact hx
      handle_thread := fun t' x hx => by
        unfold gsInc at hx; dsimp only at hx
        by_cases h : t' = t ∧ x = o
        · exact h.1 ▸ ht_mem
        · have hne : t' ≠ t ∨ x ≠ o := if h1 : t' = t then Or.inr (fun h2 => h ⟨h1, h2⟩) else Or.inl h1
          rw [upd2_other _ _ _ _ _ _ hne] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by
        rw [hlive_eq]; unfold gsInc at hx; dsimp only at hx
        by_cases h : t' = t ∧ x = o
        · exact h.2 ▸ ho_live
        · have hne : t' ≠ t ∨ x ≠ o := if h1 : t' = t then Or.inr (fun h2 => h ⟨h1, h2⟩) else Or.inl h1
          rw [upd2_other _ _ _ _ _ _ hne] at hx; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by
        rw [hlive_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hlive_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x owner rc hx => by
        unfold totalRefs; rw [hoc x, hrc x, htr x]
        by_cases hxo : x = o
        · subst hxo; simp only [gsInc, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm] at hx
          obtain ⟨rfl, rfl⟩ := hx
          have ⟨hpos, heq⟩ := I.st_rc_exact x _ _ hm
          unfold totalRefs at heq; simp only [↓reduceIte]; omega
        · simp only [gsInc, upd_other _ _ _ _ hxo] at hx
          have ⟨hpos, heq⟩ := I.st_rc_exact x owner rc hx
          unfold totalRefs at heq; simp only [hxo, ↓reduceIte]; omega
      mt_rc_exact := fun x rc hx => by
        unfold totalRefs; rw [hoc x, hrc x, htr x]
        by_cases hxo : x = o
        · subst hxo; simp only [gsInc, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm] at hx
          subst hx
          have ⟨hpos, heq⟩ := I.mt_rc_exact x _ hm
          unfold totalRefs at heq; simp only [↓reduceIte]; omega
        · simp only [gsInc, upd_other _ _ _ _ hxo] at hx
          have ⟨hpos, heq⟩ := I.mt_rc_exact x rc hx
          unfold totalRefs at heq; simp only [hxo, ↓reduceIte]; omega
      st_owner_only := fun x owner rc t' hx hpos => by
        by_cases hxo : x = o
        · subst hxo; simp only [gsInc, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm] at hx
          obtain ⟨rfl, rfl⟩ := hx
          by_cases htt : t' = t
          · subst htt; exact I.st_owner_only x _ _ t' hm ht
          · simp only [gsInc, upd2_other _ _ _ _ _ _ (Or.inl htt)] at hpos
            exact I.st_owner_only x _ _ t' hm hpos
        · simp only [gsInc, upd_other _ _ _ _ hxo] at hx
          simp only [gsInc, upd2_other _ _ _ _ _ _ (Or.inr hxo)] at hpos
          exact I.st_owner_only x owner rc t' hx hpos
      st_child_owner := fun p own_p rc_p c own_c rc_c hp hmem hc => by
        rw [hcs_eq] at hmem
        have hp' : ∃ r, (s.objs p).mode = .st own_p r := by
          by_cases hpo : p = o
          · subst hpo; simp only [gsInc, upd_same] at hp; cases hm : (s.objs p).mode <;> simp [hm] at hp
            obtain ⟨rfl, _⟩ := hp; exact ⟨_, rfl⟩
          · simp only [gsInc, upd_other _ _ _ _ hpo] at hp; exact ⟨rc_p, hp⟩
        have hc' : ∃ r, (s.objs c).mode = .st own_c r := by
          by_cases hco : c = o
          · subst hco; simp only [gsInc, upd_same] at hc; cases hm : (s.objs c).mode <;> simp [hm] at hc
            obtain ⟨rfl, _⟩ := hc; exact ⟨_, rfl⟩
          · simp only [gsInc, upd_other _ _ _ _ hco] at hc; exact ⟨rc_c, hc⟩
        rcases hp' with ⟨r1, hp1⟩; rcases hc' with ⟨r2, hc1⟩
        exact I.st_child_owner p own_p r1 c own_c r2 hp1 hmem hc1
      st_ref_owner := fun r x owner rc hr hv hx => by
        by_cases hxo : x = o
        · subst hxo; simp only [gsInc, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact I.st_ref_owner r x _ _ hr hv hm
        · simp only [gsInc, upd_other _ _ _ _ hxo] at hx
          exact I.st_ref_owner r x owner rc hr hv hx
      mt_closed := fun p c hp hc => by
        rw [hsh_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.mt_closed p c hp hc }

private theorem graphInv_decNonLast {s : GraphState} (I : GraphInv s) {t o}
    (ht : 0 < s.handles t o)
    (hnot1 : (∀ owner, (s.objs o).mode ≠ .st owner 1) ∧ (s.objs o).mode ≠ .mt 1) :
    GraphInv (gsDecNonLast t o s) := by
  have ht_mem : t ∈ s.activeThreads := I.handle_thread t o ht
  have ho_live : (s.objs o).mode.isLive = true := I.handle_live t o ht
  have hlive_eq : ∀ x, ((gsDecNonLast t o s).objs x).mode.isLive = (s.objs x).mode.isLive := by
    intro x; unfold gsDecNonLast; dsimp only
    by_cases hx : x = o
    · subst hx; simp only [upd_same]; cases hm : (s.objs x).mode <;> simp [hm, ObjMode.isLive]
    · simp [upd_other _ _ _ _ hx]
  have hsh_eq : ∀ x, ((gsDecNonLast t o s).objs x).mode.isSharedSafe = (s.objs x).mode.isSharedSafe := by
    intro x; unfold gsDecNonLast; dsimp only
    by_cases hx : x = o
    · subst hx; simp only [upd_same]; cases hm : (s.objs x).mode <;> simp [hm, ObjMode.isSharedSafe]
    · simp [upd_other _ _ _ _ hx]
  have hcs_eq : ∀ x, ((gsDecNonLast t o s).objs x).children = (s.objs x).children := by
    intro x; unfold gsDecNonLast; dsimp only
    by_cases hx : x = o
    · subst hx; simp only [upd_same]; cases (s.objs x).mode <;> rfl
    · simp [upd_other _ _ _ _ hx]
  have htr := threadRefs_upd2_dec (s' := gsDecNonLast t o s) I ht_mem ht rfl rfl
  have hoc : ∀ x, objChildRefs (gsDecNonLast t o s) x = objChildRefs s x := fun x =>
    listSum_map_congr (fun p _ => by rw [hlive_eq p, hcs_eq p])
  have hrc : ∀ x, refCellRefs (gsDecNonLast t o s) x = refCellRefs s x := fun _ => rfl
  have hhandle_le : ∀ t' x, (gsDecNonLast t o s).handles t' x ≤ s.handles t' x := by
    intro t' x; unfold gsDecNonLast; dsimp only
    by_cases h : t' = t ∧ x = o
    · rw [h.1, h.2, upd2_same]; omega
    · have hne : t' ≠ t ∨ x ≠ o := if h1 : t' = t then Or.inr (fun h2 => h ⟨h1, h2⟩) else Or.inl h1
      rw [upd2_other _ _ _ _ _ _ hne]; exact Nat.le_refl _
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hlive_eq x])
      unalloc_empty := fun x hx => by
        rw [hcs_eq]; apply I.unalloc_empty
        by_cases hxo : x = o
        · subst hxo; simp only [gsDecNonLast, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm, ObjMode.isLive] at hx ho_live
        · simp only [gsDecNonLast, upd_other _ _ _ _ hxo] at hx; exact hx
      freed_empty := fun x hx => by
        rw [hcs_eq]; apply I.freed_empty
        by_cases hxo : x = o
        · subst hxo; simp only [gsDecNonLast, upd_same] at hx
          cases hm : (s.objs x).mode <;> simp [hm, ObjMode.isLive] at hx ho_live
        · simp only [gsDecNonLast, upd_other _ _ _ _ hxo] at hx; exact hx
      handle_thread := fun t' x hx => I.handle_thread t' x (Nat.lt_of_lt_of_le hx (hhandle_le t' x))
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by
        rw [hlive_eq]; exact I.handle_live t' x (Nat.lt_of_lt_of_le hx (hhandle_le t' x))
      child_live := fun p c hp hc => by
        rw [hlive_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hlive_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x owner rc hx => by
        unfold totalRefs; rw [hoc x, hrc x]
        have htr' := htr x
        by_cases hxo : x = o
        · subst hxo; simp only [gsDecNonLast, upd_same] at hx
          cases hm : (s.objs x).mode with
          | st own' rc' =>
            simp only [hm, ObjMode.st.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            have ⟨hpos, heq⟩ := I.st_rc_exact x own' rc' hm
            have hne1 : rc' ≠ 1 := fun h => hnot1.1 own' (h ▸ hm)
            unfold totalRefs at heq; simp only [↓reduceIte] at htr'; omega
          | _ => simp [hm] at hx
        · simp only [gsDecNonLast, upd_other _ _ _ _ hxo] at hx
          have ⟨hpos, heq⟩ := I.st_rc_exact x owner rc hx
          unfold totalRefs at heq; simp only [hxo, ↓reduceIte] at htr'; omega
      mt_rc_exact := fun x rc hx => by
        unfold totalRefs; rw [hoc x, hrc x]
        have htr' := htr x
        by_cases hxo : x = o
        · subst hxo; simp only [gsDecNonLast, upd_same] at hx
          cases hm : (s.objs x).mode with
          | mt rc' =>
            simp only [hm, ObjMode.mt.injEq] at hx; subst hx
            have ⟨hpos, heq⟩ := I.mt_rc_exact x rc' hm
            have hne1 : rc' ≠ 1 := fun h => hnot1.2 (h ▸ hm)
            unfold totalRefs at heq; simp only [↓reduceIte] at htr'; omega
          | _ => simp [hm] at hx
        · simp only [gsDecNonLast, upd_other _ _ _ _ hxo] at hx
          have ⟨hpos, heq⟩ := I.mt_rc_exact x rc hx
          unfold totalRefs at heq; simp only [hxo, ↓reduceIte] at htr'; omega
      st_owner_only := fun x owner rc t' hx hpos => by
        have hpos' := Nat.lt_of_lt_of_le hpos (hhandle_le t' x)
        by_cases hxo : x = o
        · subst hxo; simp only [gsDecNonLast, upd_same] at hx
          cases hm : (s.objs x).mode with
          | st own' rc' => simp only [hm, ObjMode.st.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; exact I.st_owner_only x own' rc' t' hm hpos'
          | _ => simp [hm] at hx
        · simp only [gsDecNonLast, upd_other _ _ _ _ hxo] at hx
          exact I.st_owner_only x owner rc t' hx hpos'
      st_child_owner := fun p own_p rc_p c own_c rc_c hp hmem hc => by
        rw [hcs_eq] at hmem
        have hp' : ∃ r, (s.objs p).mode = .st own_p r := by
          by_cases hpo : p = o
          · subst hpo; simp only [gsDecNonLast, upd_same] at hp
            cases hm : (s.objs p).mode with
            | st own' rc' => simp only [hm, ObjMode.st.injEq] at hp; obtain ⟨rfl, _⟩ := hp; exact ⟨rc', rfl⟩
            | _ => simp [hm] at hp
          · simp only [gsDecNonLast, upd_other _ _ _ _ hpo] at hp; exact ⟨rc_p, hp⟩
        have hc' : ∃ r, (s.objs c).mode = .st own_c r := by
          by_cases hco : c = o
          · subst hco; simp only [gsDecNonLast, upd_same] at hc
            cases hm : (s.objs c).mode with
            | st own' rc' => simp only [hm, ObjMode.st.injEq] at hc; obtain ⟨rfl, _⟩ := hc; exact ⟨rc', rfl⟩
            | _ => simp [hm] at hc
          · simp only [gsDecNonLast, upd_other _ _ _ _ hco] at hc; exact ⟨rc_c, hc⟩
        rcases hp' with ⟨r1, hp1⟩; rcases hc' with ⟨r2, hc1⟩
        exact I.st_child_owner p own_p r1 c own_c r2 hp1 hmem hc1
      st_ref_owner := fun r x owner rc hr hv hx => by
        by_cases hxo : x = o
        · subst hxo; simp only [gsDecNonLast, upd_same] at hx
          cases hm : (s.objs x).mode with
          | st own' rc' => simp only [hm, ObjMode.st.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; exact I.st_ref_owner r x own' rc' hr hv hm
          | _ => simp [hm] at hx
        · simp only [gsDecNonLast, upd_other _ _ _ _ hxo] at hx
          exact I.st_ref_owner r x owner rc hr hv hx
      mt_closed := fun p c hp hc => by
        rw [hsh_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.mt_closed p c hp hc }

private theorem graphInv_decLastFree {s : GraphState} (I : GraphInv s) {t o}
    (ht : 0 < s.handles t o)
    (h1 : (∃ owner, (s.objs o).mode = .st owner 1) ∨ (s.objs o).mode = .mt 1) :
    GraphInv (gsDecLastFree t o s) := by
  have ⟨hto1, hother_t, hno_parent, hno_ref⟩ := exclusive_means_sole_handle I ht h1
  have ht_mem : t ∈ s.activeThreads := I.handle_thread t o ht
  have ho_live : (s.objs o).mode.isLive = true := I.handle_live t o ht
  have ho_mem : o ∈ s.activeObjs := I.live_obj_mem o ho_live
  have ho_not_self : o ∉ (s.objs o).children := hno_parent o ho_live
  have hcnt_self : countIn o (s.objs o).children = 0 := (countIn_eq_zero_iff ..).mpr ho_not_self
  have htr_eq : ∀ x, threadRefs (gsDecLastFree t o s) x + (if x = o then 1 else 0) =
      threadRefs s x + countIn x (s.objs o).children := by
    intro x; unfold threadRefs gsDecLastFree; dsimp only
    have hsw := listSum_map_single
      (f := fun t' => if t' = t then (if x = o then s.handles t o - 1 else s.handles t x) + countIn x (s.objs o).children else s.handles t' x)
      (g := fun t' => s.handles t' x) I.threads_nodup ht_mem
      (fun t' _ hne => by simp [hne])
    simp only [↓reduceIte] at hsw
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte, hto1, hcnt_self] at hsw ⊢; omega
    · simp only [hxo, ↓reduceIte] at hsw ⊢; omega
  have hoc_eq : ∀ x, objChildRefs (gsDecLastFree t o s) x + countIn x (s.objs o).children =
      objChildRefs s x := by
    intro x; unfold objChildRefs gsDecLastFree; dsimp only
    have hsw := listSum_map_single
      (f := fun p => if (upd s.objs o { mode := .freed, children := [] } p).mode.isLive then
                       countIn x (upd s.objs o { mode := .freed, children := [] } p).children else 0)
      (g := fun p => if (s.objs p).mode.isLive then countIn x (s.objs p).children else 0)
      I.objs_nodup ho_mem (fun p _ hne => by simp [upd_other _ _ _ _ hne])
    simp only [upd_same, ho_live, ↓reduceIte, show ObjMode.freed.isLive = false from rfl, Bool.false_eq_true] at hsw
    omega
  have htot_other : ∀ x, x ≠ o → totalRefs (gsDecLastFree t o s) x = totalRefs s x := by
    intro x hne; unfold totalRefs
    have h1' := htr_eq x; simp only [hne, ↓reduceIte] at h1'
    have h2' := hoc_eq x
    have h3' : refCellRefs (gsDecLastFree t o s) x = refCellRefs s x := rfl
    omega
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same, ObjMode.isLive] at hx
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx; exact I.live_obj_mem x hx
      unalloc_empty := fun x hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same] at hx
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx ⊢; exact I.unalloc_empty x hx
      freed_empty := fun x hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same]
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx ⊢; exact I.freed_empty x hx
      handle_thread := fun t' x hx => by
        unfold gsDecLastFree at hx; dsimp only at hx
        by_cases htt : t' = t
        · exact htt ▸ ht_mem
        · simp only [htt, ↓reduceIte] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by
        unfold gsDecLastFree at hx ⊢; dsimp only at hx ⊢
        by_cases hxo : x = o
        · subst hxo
          by_cases htt : t' = t
          · subst htt; simp [hto1, hcnt_self] at hx
          · simp only [htt, ↓reduceIte] at hx; rw [hother_t t' htt] at hx; cases hx
        · simp only [upd_other _ _ _ _ hxo]
          by_cases htt : t' = t
          · subst htt; simp only [hxo, ↓reduceIte] at hx
            by_cases hpos : 0 < s.handles t' x
            · exact I.handle_live t' x hpos
            · have hcpos : 0 < countIn x (s.objs o).children := by omega
              exact I.child_live o x ho_live ((countIn_pos_iff ..).mp hcpos)
          · simp only [htt, ↓reduceIte] at hx; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by
        by_cases hpo : p = o
        · subst hpo; simp [gsDecLastFree, upd_same, ObjMode.isLive] at hp
        · simp only [gsDecLastFree, upd_other _ _ _ _ hpo] at hp hc
          have hco : c ≠ o := fun heq => hno_parent p hp (heq ▸ hc)
          simp only [gsDecLastFree, upd_other _ _ _ _ hco]; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by
        have hxo : x ≠ o := fun heq => hno_ref r hr (heq ▸ hv)
        simp only [gsDecLastFree, upd_other _ _ _ _ hxo]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x owner rc hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same] at hx
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx
          rw [htot_other x hxo]; exact I.st_rc_exact x owner rc hx
      mt_rc_exact := fun x rc hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same] at hx
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx
          rw [htot_other x hxo]; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x owner rc t' hx hpos => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same] at hx
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx
          unfold gsDecLastFree at hpos; dsimp only at hpos
          by_cases htt : t' = t
          · subst htt; simp only [hxo, ↓reduceIte] at hpos
            by_cases hp1 : 0 < s.handles t' x
            · exact I.st_owner_only x owner rc t' hx hp1
            · have hcpos : 0 < countIn x (s.objs o).children := by omega
              have hmem := (countIn_pos_iff ..).mp hcpos
              rcases h1 with ⟨own_o, hst_o⟩ | hmt_o
              · have ht_eq : t' = own_o := I.st_owner_only o own_o 1 t' hst_o ht
                exact ht_eq.trans (I.st_child_owner o own_o 1 x owner rc hst_o hmem hx).symm
              · have hsh := I.mt_closed o x (by simp [hmt_o, ObjMode.isSharedSafe]) hmem
                simp [hx, ObjMode.isSharedSafe] at hsh
          · simp only [htt, ↓reduceIte] at hpos; exact I.st_owner_only x owner rc t' hx hpos
      st_child_owner := fun p own_p rc_p c own_c rc_c hp hmem hc => by
        by_cases hpo : p = o
        · subst hpo; simp [gsDecLastFree, upd_same] at hp
        · simp only [gsDecLastFree, upd_other _ _ _ _ hpo] at hp hmem
          by_cases hco : c = o
          · subst hco; simp [gsDecLastFree, upd_same] at hc
          · simp only [gsDecLastFree, upd_other _ _ _ _ hco] at hc
            exact I.st_child_owner p own_p rc_p c own_c rc_c hp hmem hc
      st_ref_owner := fun r x owner rc hr hv hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsDecLastFree, upd_same] at hx
        · simp only [gsDecLastFree, upd_other _ _ _ _ hxo] at hx
          exact I.st_ref_owner r x owner rc hr hv hx
      mt_closed := fun p c hp hc => by
        by_cases hpo : p = o
        · subst hpo; simp [gsDecLastFree, upd_same, ObjMode.isSharedSafe] at hp
        · simp only [gsDecLastFree, upd_other _ _ _ _ hpo] at hp hc
          have hco : c ≠ o := fun heq => hno_parent p (by cases hm : (s.objs p).mode <;> simp [hm, ObjMode.isSharedSafe, ObjMode.isLive] at hp ⊢) (heq ▸ hc)
          simp only [gsDecLastFree, upd_other _ _ _ _ hco]; exact I.mt_closed p c hp hc }

private theorem graphInv_allocSt {s : GraphState} (I : GraphInv s) {t o} {cs : List ObjId}
    (ht_mem : t ∈ s.activeThreads) (ho : (s.objs o).mode = .unalloc)
    (hcs : ∀ c, countIn c cs ≤ s.handles t c) :
    GraphInv (gsAllocSt t o cs s) := by
  have ho_not_live : (s.objs o).mode.isLive = false := by rw [ho]; rfl
  have ho_no_h : ∀ t', s.handles t' o = 0 := fun t' => by
    cases hh : s.handles t' o with
    | zero => rfl
    | succ k => have := I.handle_live t' o (by omega); rw [ho_not_live] at this; cases this
  have ho_not_cs : o ∉ cs := fun hm => by
    have h1 := (countIn_pos_iff o cs).mpr hm
    have h2 := hcs o; rw [ho_no_h t] at h2; omega
  have hcnt_o : countIn o cs = 0 := (countIn_eq_zero_iff ..).mpr ho_not_cs
  have ho_no_parent : ∀ p, (s.objs p).mode.isLive = true → o ∉ (s.objs p).children := fun p hp hm => by
    have := I.child_live p o hp hm; rw [ho_not_live] at this; cases this
  have ho_no_ref : ∀ r, (s.refs r).allocated = true → (s.refs r).val ≠ some o := fun r hr hv => by
    have := I.ref_val_live r o hr hv; rw [ho_not_live] at this; cases this
  have htr_eq : ∀ x, threadRefs (gsAllocSt t o cs s) x =
      if x = o then 1 else threadRefs s x - countIn x cs := by
    intro x; unfold threadRefs gsAllocSt; dsimp only
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte]
      have hsw := listSum_map_single
        (f := fun t' => if t' = t then 1 else s.handles t' x)
        (g := fun t' => s.handles t' x) I.threads_nodup ht_mem
        (fun t' _ hne => by simp [hne])
      simp only [↓reduceIte] at hsw
      have hz : listSum (s.activeThreads.map (fun t' => s.handles t' x)) = 0 :=
        listSum_map_zero (fun t' _ => ho_no_h t')
      rw [ho_no_h t, hz] at hsw; omega
    · simp only [hxo, ↓reduceIte]
      have hsw := listSum_map_single
        (f := fun t' => if t' = t then s.handles t x - countIn x cs else s.handles t' x)
        (g := fun t' => s.handles t' x) I.threads_nodup ht_mem
        (fun t' _ hne => by simp [hne])
      simp only [↓reduceIte] at hsw
      have hle : countIn x cs ≤ s.handles t x := hcs x
      have hge : s.handles t x ≤ listSum (s.activeThreads.map (fun t' => s.handles t' x)) :=
        listSum_map_le_mem (f := fun t' => s.handles t' x) ht_mem
      omega
  have hoc_eq : ∀ x, objChildRefs (gsAllocSt t o cs s) x =
      objChildRefs s x + countIn x cs := by
    intro x; unfold objChildRefs gsAllocSt; dsimp only
    by_cases hmem : o ∈ s.activeObjs
    · simp only [hmem, ↓reduceIte]
      have hsw := listSum_map_single
        (f := fun p => if (upd s.objs o { mode := .st t 1, children := cs } p).mode.isLive then
                         countIn x (upd s.objs o { mode := .st t 1, children := cs } p).children else 0)
        (g := fun p => if (s.objs p).mode.isLive then countIn x (s.objs p).children else 0)
        I.objs_nodup hmem (fun p _ hne => by simp [upd_other _ _ _ _ hne])
      simp only [upd_same, show (ObjMode.st t 1).isLive = true from rfl, ho_not_live,
                 Bool.false_eq_true, ↓reduceIte] at hsw
      omega
    · simp only [hmem, ↓reduceIte, List.map_cons, listSum_cons, upd_same,
                 show (ObjMode.st t 1).isLive = true from rfl, ↓reduceIte]
      have hcongr := listSum_map_congr (xs := s.activeObjs)
        (f := fun p => if (upd s.objs o { mode := .st t 1, children := cs } p).mode.isLive then
                         countIn x (upd s.objs o { mode := .st t 1, children := cs } p).children else 0)
        (g := fun p => if (s.objs p).mode.isLive then countIn x (s.objs p).children else 0)
        (fun p hp => by have hne : p ≠ o := fun heq => hmem (heq ▸ hp); simp [upd_other _ _ _ _ hne])
      rw [hcongr]; omega
  have htr_ge : ∀ x, x ≠ o → countIn x cs ≤ threadRefs s x := fun x _ =>
    Nat.le_trans (hcs x) (listSum_map_le_mem (f := fun t' => s.handles t' x) ht_mem)
  have htot_other : ∀ x, x ≠ o → totalRefs (gsAllocSt t o cs s) x = totalRefs s x := fun x hne => by
    unfold totalRefs; rw [htr_eq x, hoc_eq x]; simp only [hne, ↓reduceIte]
    have hge := htr_ge x hne
    have hrc : refCellRefs (gsAllocSt t o cs s) x = refCellRefs s x := rfl
    omega
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := by
        unfold gsAllocSt; dsimp only
        by_cases hm : o ∈ s.activeObjs
        · simp [hm, I.objs_nodup]
        · simp only [hm, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hm, I.objs_nodup⟩
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => by
        unfold gsAllocSt; dsimp only
        by_cases hxo : x = o
        · subst hxo; by_cases hm : x ∈ s.activeObjs <;> simp [hm]
        · simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx
          have hm' := I.live_obj_mem x hx
          by_cases hm : o ∈ s.activeObjs <;> simp [hm, hm']
      unalloc_empty := fun x hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsAllocSt, upd_same] at hx
        · simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx ⊢; exact I.unalloc_empty x hx
      freed_empty := fun x hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsAllocSt, upd_same] at hx
        · simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx ⊢; exact I.freed_empty x hx
      handle_thread := fun t' x hx => by
        unfold gsAllocSt at hx; dsimp only at hx
        by_cases htt : t' = t
        · exact htt ▸ ht_mem
        · simp only [htt, ↓reduceIte] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by
        unfold gsAllocSt at hx ⊢; dsimp only at hx ⊢
        by_cases hxo : x = o
        · subst hxo; simp [upd_same, ObjMode.isLive]
        · simp only [upd_other _ _ _ _ hxo]
          by_cases htt : t' = t
          · subst htt; simp only [hxo, ↓reduceIte] at hx
            exact I.handle_live t' x (by omega)
          · simp only [htt, ↓reduceIte] at hx; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by
        by_cases hpo : p = o
        · subst hpo; simp only [gsAllocSt, upd_same] at hc
          have hne : c ≠ p := fun heq => ho_not_cs (heq ▸ hc)
          have hpos : 0 < s.handles t c := Nat.lt_of_lt_of_le ((countIn_pos_iff c cs).mpr hc) (hcs c)
          simp only [gsAllocSt, upd_other _ _ _ _ hne]; exact I.handle_live t c hpos
        · simp only [gsAllocSt, upd_other _ _ _ _ hpo] at hp hc
          have hco : c ≠ o := fun heq => ho_no_parent p hp (heq ▸ hc)
          simp only [gsAllocSt, upd_other _ _ _ _ hco]; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by
        have hxo : x ≠ o := fun heq => ho_no_ref r hr (heq ▸ hv)
        simp only [gsAllocSt, upd_other _ _ _ _ hxo]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x owner rc hx => by
        by_cases hxo : x = o
        · subst hxo; simp only [gsAllocSt, upd_same, ObjMode.st.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          refine ⟨Nat.one_pos, ?_⟩
          unfold totalRefs; rw [htr_eq x, hoc_eq x]; simp only [↓reduceIte, hcnt_o]
          have hoc0 : objChildRefs s x = 0 := listSum_map_zero (fun p _ => by
            by_cases hpl : (s.objs p).mode.isLive = true
            · simp only [hpl, ↓reduceIte]; exact (countIn_eq_zero_iff ..).mpr (ho_no_parent p hpl)
            · simp [hpl])
          have hrc0 : refCellRefs s x = 0 := listSum_map_zero (fun r _ => by
            by_cases hra : (s.refs r).allocated = true
            · have hnv := ho_no_ref r hra; simp [hra, hnv]
            · simp [hra])
          have hrc' : refCellRefs (gsAllocSt t x cs s) x = refCellRefs s x := rfl
          omega
        · simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx
          rw [htot_other x hxo]; exact I.st_rc_exact x owner rc hx
      mt_rc_exact := fun x rc hx => by
        by_cases hxo : x = o
        · subst hxo; simp [gsAllocSt, upd_same] at hx
        · simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx
          rw [htot_other x hxo]; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x owner rc t' hx hpos => by
        by_cases hxo : x = o
        · subst hxo; simp only [gsAllocSt, upd_same, ObjMode.st.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          by_cases htt : t' = t
          · exact htt
          · unfold gsAllocSt at hpos; dsimp only at hpos; simp only [htt, ↓reduceIte] at hpos
            rw [ho_no_h t'] at hpos; cases hpos
        · simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx
          unfold gsAllocSt at hpos; dsimp only at hpos
          by_cases htt : t' = t
          · subst htt; simp only [hxo, ↓reduceIte] at hpos
            exact I.st_owner_only x owner rc t' hx (by omega)
          · simp only [htt, ↓reduceIte] at hpos; exact I.st_owner_only x owner rc t' hx hpos
      st_child_owner := fun p own_p rc_p c own_c rc_c hp hmem hc => by
        by_cases hpo : p = o
        · subst hpo; simp only [gsAllocSt, upd_same, ObjMode.st.injEq] at hp hmem
          obtain ⟨rfl, rfl⟩ := hp
          have hco : c ≠ p := fun heq => ho_not_cs (heq ▸ hmem)
          simp only [gsAllocSt, upd_other _ _ _ _ hco] at hc
          have hpos : 0 < s.handles t c := Nat.lt_of_lt_of_le ((countIn_pos_iff c cs).mpr hmem) (hcs c)
          exact (I.st_owner_only c own_c rc_c t hc hpos).symm
        · simp only [gsAllocSt, upd_other _ _ _ _ hpo] at hp hmem
          have hco : c ≠ o := fun heq => ho_no_parent p (by rw [hp]; rfl) (heq ▸ hmem)
          simp only [gsAllocSt, upd_other _ _ _ _ hco] at hc
          exact I.st_child_owner p own_p rc_p c own_c rc_c hp hmem hc
      st_ref_owner := fun r x owner rc hr hv hx => by
        have hxo : x ≠ o := fun heq => ho_no_ref r hr (heq ▸ hv)
        simp only [gsAllocSt, upd_other _ _ _ _ hxo] at hx
        exact I.st_ref_owner r x owner rc hr hv hx
      mt_closed := fun p c hp hc => by
        by_cases hpo : p = o
        · subst hpo; simp [gsAllocSt, upd_same, ObjMode.isSharedSafe] at hp
        · simp only [gsAllocSt, upd_other _ _ _ _ hpo] at hp hc
          have hco : c ≠ o := fun heq => ho_no_parent p
            (by cases hm : (s.objs p).mode <;> simp [hm, ObjMode.isSharedSafe, ObjMode.isLive] at hp ⊢) (heq ▸ hc)
          simp only [gsAllocSt, upd_other _ _ _ _ hco]; exact I.mt_closed p c hp hc }

private theorem graphInv_markMtSet {s : GraphState} (I : GraphInv s) {t : ThreadId} {inSet : ObjId → Bool}
    (h_st : ∀ o, inSet o = true → ∃ rc, (s.objs o).mode = .st t rc)
    (h_closed : ∀ p c, inSet p = true → c ∈ (s.objs p).children →
      inSet c = true ∨ (s.objs c).mode.isSharedSafe = true) :
    GraphInv (gsMarkMtSet inSet s) := by
  have hlive_eq : ∀ x, ((gsMarkMtSet inSet s).objs x).mode.isLive = (s.objs x).mode.isLive := by
    intro x; unfold gsMarkMtSet; dsimp only
    by_cases h : inSet x = true
    · obtain ⟨rc, hst⟩ := h_st x h; simp [h, hst, ObjMode.isLive]
    · simp [h]
  have hcs_eq : ∀ x, ((gsMarkMtSet inSet s).objs x).children = (s.objs x).children := by
    intro x; unfold gsMarkMtSet; dsimp only
    by_cases h : inSet x = true
    · obtain ⟨rc, hst⟩ := h_st x h; simp [h, hst]
    · simp [h]
  have htot_eq : ∀ x, totalRefs (gsMarkMtSet inSet s) x = totalRefs s x := fun x => by
    have hoc : objChildRefs (gsMarkMtSet inSet s) x = objChildRefs s x :=
      listSum_map_congr (fun p _ => by rw [hlive_eq p, hcs_eq p])
    unfold totalRefs; rw [hoc]; rfl
  have hst_back : ∀ x own rc, ((gsMarkMtSet inSet s).objs x).mode = .st own rc →
      inSet x = false ∧ (s.objs x).mode = .st own rc := by
    intro x own rc hx; unfold gsMarkMtSet at hx; dsimp only at hx
    cases hi : inSet x with
    | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨rfl, hx⟩
    | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hlive_eq x])
      unalloc_empty := fun x hx => by
        rw [hcs_eq]; apply I.unalloc_empty
        unfold gsMarkMtSet at hx; dsimp only at hx
        cases hi : inSet x with
        | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
        | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
      freed_empty := fun x hx => by
        rw [hcs_eq]; apply I.freed_empty
        unfold gsMarkMtSet at hx; dsimp only at hx
        cases hi : inSet x with
        | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
        | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
      handle_thread := I.handle_thread
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by rw [hlive_eq]; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by rw [hlive_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hlive_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x own rc hx => by rw [htot_eq]; exact I.st_rc_exact x own rc (hst_back x own rc hx).2
      mt_rc_exact := fun x rc hx => by
        rw [htot_eq]; unfold gsMarkMtSet at hx; dsimp only at hx
        cases hi : inSet x with
        | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact I.mt_rc_exact x rc hx
        | true =>
          obtain ⟨r, hst⟩ := h_st x hi; simp only [hi, ↓reduceIte, hst, ObjMode.mt.injEq] at hx
          subst hx; exact I.st_rc_exact x t r hst
      st_owner_only := fun x own rc t' hx hp => I.st_owner_only x own rc t' (hst_back x own rc hx).2 hp
      st_child_owner := fun p op rp c oc rc hp hm hc => by
        rw [hcs_eq] at hm; exact I.st_child_owner p op rp c oc rc (hst_back p op rp hp).2 hm (hst_back c oc rc hc).2
      st_ref_owner := fun r x own rc hr hv hx => I.st_ref_owner r x own rc hr hv (hst_back x own rc hx).2
      mt_closed := fun p c hp hc => by
        rw [hcs_eq] at hc
        have hsh_mono : ∀ y, (s.objs y).mode.isSharedSafe = true → ((gsMarkMtSet inSet s).objs y).mode.isSharedSafe = true := by
          intro y hy; unfold gsMarkMtSet; dsimp only
          cases hi : inSet y with
          | false => simp [hy]
          | true => obtain ⟨r, hst⟩ := h_st y hi; simp [hst, ObjMode.isSharedSafe]
        cases hi : inSet p with
        | true =>
          rcases h_closed p c hi hc with hc_in | hc_sh
          · obtain ⟨r, hst⟩ := h_st c hc_in; unfold gsMarkMtSet; dsimp only; simp [hc_in, hst, ObjMode.isSharedSafe]
          · exact hsh_mono c hc_sh
        | false =>
          unfold gsMarkMtSet at hp; dsimp only at hp; simp only [hi, Bool.false_eq_true, ↓reduceIte] at hp
          exact hsh_mono c (I.mt_closed p c hp hc) }

private theorem graphInv_freezeSticky {s : GraphState} (I : GraphInv s) {o rc}
    (hmt : (s.objs o).mode = .mt rc) :
    GraphInv (gsFreezeSticky o s) := by
  have hlive_eq : ∀ x, ((gsFreezeSticky o s).objs x).mode.isLive = (s.objs x).mode.isLive := by
    intro x; unfold gsFreezeSticky; dsimp only
    by_cases h : x = o
    · subst h; simp [upd_same, hmt, ObjMode.isLive]
    · simp [upd_other _ _ _ _ h]
  have hsh_eq : ∀ x, ((gsFreezeSticky o s).objs x).mode.isSharedSafe = (s.objs x).mode.isSharedSafe := by
    intro x; unfold gsFreezeSticky; dsimp only
    by_cases h : x = o
    · subst h; simp [upd_same, hmt, ObjMode.isSharedSafe]
    · simp [upd_other _ _ _ _ h]
  have hcs_eq : ∀ x, ((gsFreezeSticky o s).objs x).children = (s.objs x).children := by
    intro x; unfold gsFreezeSticky; dsimp only
    by_cases h : x = o <;> simp [h]
  have htot_eq : ∀ x, totalRefs (gsFreezeSticky o s) x = totalRefs s x := fun x => by
    have hoc : objChildRefs (gsFreezeSticky o s) x = objChildRefs s x :=
      listSum_map_congr (fun p _ => by rw [hlive_eq p, hcs_eq p])
    unfold totalRefs; rw [hoc]; rfl
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hlive_eq x])
      unalloc_empty := fun x hx => by
        rw [hcs_eq]; apply I.unalloc_empty
        by_cases h : x = o
        · subst h; simp [gsFreezeSticky, upd_same] at hx
        · simp only [gsFreezeSticky, upd_other _ _ _ _ h] at hx; exact hx
      freed_empty := fun x hx => by
        rw [hcs_eq]; apply I.freed_empty
        by_cases h : x = o
        · subst h; simp [gsFreezeSticky, upd_same] at hx
        · simp only [gsFreezeSticky, upd_other _ _ _ _ h] at hx; exact hx
      handle_thread := I.handle_thread
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by rw [hlive_eq]; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by rw [hlive_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hlive_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x own r hx => by
        by_cases h : x = o
        · subst h; simp [gsFreezeSticky, upd_same] at hx
        · simp only [gsFreezeSticky, upd_other _ _ _ _ h] at hx; rw [htot_eq]; exact I.st_rc_exact x own r hx
      mt_rc_exact := fun x r hx => by
        by_cases h : x = o
        · subst h; simp [gsFreezeSticky, upd_same] at hx
        · simp only [gsFreezeSticky, upd_other _ _ _ _ h] at hx; rw [htot_eq]; exact I.mt_rc_exact x r hx
      st_owner_only := fun x own r t' hx hp => by
        by_cases h : x = o
        · subst h; simp [gsFreezeSticky, upd_same] at hx
        · simp only [gsFreezeSticky, upd_other _ _ _ _ h] at hx; exact I.st_owner_only x own r t' hx hp
      st_child_owner := fun p op rp c oc r' hp hm hc => by
        rw [hcs_eq] at hm
        by_cases h1 : p = o
        · subst h1; simp [gsFreezeSticky, upd_same] at hp
        · by_cases h2 : c = o
          · subst h2; simp [gsFreezeSticky, upd_same] at hc
          · simp only [gsFreezeSticky, upd_other _ _ _ _ h1] at hp
            simp only [gsFreezeSticky, upd_other _ _ _ _ h2] at hc
            exact I.st_child_owner p op rp c oc r' hp hm hc
      st_ref_owner := fun r x own r' hr hv hx => by
        by_cases h : x = o
        · subst h; simp [gsFreezeSticky, upd_same] at hx
        · simp only [gsFreezeSticky, upd_other _ _ _ _ h] at hx; exact I.st_ref_owner r x own r' hr hv hx
      mt_closed := fun p c hp hc => by rw [hsh_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.mt_closed p c hp hc }

private theorem graphInv_markPersistentSet {s : GraphState} (I : GraphInv s) {t : ThreadId} {inSet : ObjId → Bool}
    (h_st : ∀ o, inSet o = true → ∃ rc, (s.objs o).mode = .st t rc)
    (h_closed : ∀ p c, inSet p = true → c ∈ (s.objs p).children →
      inSet c = true ∨ (s.objs c).mode.isSharedSafe = true) :
    GraphInv (gsMarkPersistentSet inSet s) := by
  have hlive_eq : ∀ x, ((gsMarkPersistentSet inSet s).objs x).mode.isLive = (s.objs x).mode.isLive := by
    intro x; unfold gsMarkPersistentSet; dsimp only
    by_cases h : inSet x = true
    · obtain ⟨rc, hst⟩ := h_st x h; simp [h, hst, ObjMode.isLive]
    · simp [h]
  have hcs_eq : ∀ x, ((gsMarkPersistentSet inSet s).objs x).children = (s.objs x).children := by
    intro x; unfold gsMarkPersistentSet; dsimp only
    by_cases h : inSet x = true
    · obtain ⟨rc, hst⟩ := h_st x h; simp [h, hst]
    · simp [h]
  have htot_eq : ∀ x, totalRefs (gsMarkPersistentSet inSet s) x = totalRefs s x := fun x => by
    have hoc : objChildRefs (gsMarkPersistentSet inSet s) x = objChildRefs s x :=
      listSum_map_congr (fun p _ => by rw [hlive_eq p, hcs_eq p])
    unfold totalRefs; rw [hoc]; rfl
  have hst_back : ∀ x own rc, ((gsMarkPersistentSet inSet s).objs x).mode = .st own rc →
      inSet x = false ∧ (s.objs x).mode = .st own rc := by
    intro x own rc hx; unfold gsMarkPersistentSet at hx; dsimp only at hx
    cases hi : inSet x with
    | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨rfl, hx⟩
    | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hlive_eq x])
      unalloc_empty := fun x hx => by
        rw [hcs_eq]; apply I.unalloc_empty
        unfold gsMarkPersistentSet at hx; dsimp only at hx
        cases hi : inSet x with
        | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
        | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
      freed_empty := fun x hx => by
        rw [hcs_eq]; apply I.freed_empty
        unfold gsMarkPersistentSet at hx; dsimp only at hx
        cases hi : inSet x with
        | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
        | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
      handle_thread := I.handle_thread
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by rw [hlive_eq]; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by rw [hlive_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hlive_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x own rc hx => by rw [htot_eq]; exact I.st_rc_exact x own rc (hst_back x own rc hx).2
      mt_rc_exact := fun x rc hx => by
        rw [htot_eq]; unfold gsMarkPersistentSet at hx; dsimp only at hx
        cases hi : inSet x with
        | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact I.mt_rc_exact x rc hx
        | true => obtain ⟨r, hst⟩ := h_st x hi; simp [hi, hst] at hx
      st_owner_only := fun x own rc t' hx hp => I.st_owner_only x own rc t' (hst_back x own rc hx).2 hp
      st_child_owner := fun p op rp c oc rc hp hm hc => by
        rw [hcs_eq] at hm; exact I.st_child_owner p op rp c oc rc (hst_back p op rp hp).2 hm (hst_back c oc rc hc).2
      st_ref_owner := fun r x own rc hr hv hx => I.st_ref_owner r x own rc hr hv (hst_back x own rc hx).2
      mt_closed := fun p c hp hc => by
        rw [hcs_eq] at hc
        have hsh_mono : ∀ y, (s.objs y).mode.isSharedSafe = true → ((gsMarkPersistentSet inSet s).objs y).mode.isSharedSafe = true := by
          intro y hy; unfold gsMarkPersistentSet; dsimp only
          cases hi : inSet y with
          | false => simp [hy]
          | true => obtain ⟨r, hst⟩ := h_st y hi; simp [hst, ObjMode.isSharedSafe]
        cases hi : inSet p with
        | true =>
          rcases h_closed p c hi hc with hc_in | hc_sh
          · obtain ⟨r, hst⟩ := h_st c hc_in; unfold gsMarkPersistentSet; dsimp only; simp [hc_in, hst, ObjMode.isSharedSafe]
          · exact hsh_mono c hc_sh
        | false =>
          unfold gsMarkPersistentSet at hp; dsimp only at hp; simp only [hi, Bool.false_eq_true, ↓reduceIte] at hp
          exact hsh_mono c (I.mt_closed p c hp hc) }

private theorem graphInv_sendShared {s : GraphState} (I : GraphInv s) {t1 t2 o}
    (hne : t1 ≠ t2) (ht2_mem : t2 ∈ s.activeThreads) (ht1 : 0 < s.handles t1 o)
    (hshared : (s.objs o).mode.isSharedSafe = true) :
    GraphInv (gsSendShared t1 t2 o s) := by
  have ht1_mem : t1 ∈ s.activeThreads := I.handle_thread t1 o ht1
  have ho_live : (s.objs o).mode.isLive = true := I.handle_live t1 o ht1
  have htr_eq : ∀ x, threadRefs (gsSendShared t1 t2 o s) x = threadRefs s x := by
    intro x; unfold threadRefs gsSendShared; dsimp only
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte]
      -- Swap `t1` first, then `t2`.
      let mid : ThreadId → Nat := fun t => if t = t1 then s.handles t1 x - 1 else s.handles t x
      have h1 := listSum_map_single (f := mid) (g := fun t => s.handles t x) I.threads_nodup ht1_mem
        (fun t _ h => by simp [mid, h])
      simp only [mid, ↓reduceIte] at h1
      have h2 := listSum_map_single
        (f := fun t => if t = t1 then s.handles t1 x - 1 else if t = t2 then s.handles t2 x + 1 else s.handles t x)
        (g := mid) I.threads_nodup ht2_mem
        (fun t _ h => by by_cases h' : t = t1 <;> simp [mid, h, h'])
      simp only [mid, hne.symm, ↓reduceIte] at h2
      omega
    · simp only [hxo, ↓reduceIte]
  have htot_eq : ∀ x, totalRefs (gsSendShared t1 t2 o s) x = totalRefs s x := fun x => by
    unfold totalRefs; rw [htr_eq x]; rfl
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := I.live_obj_mem
      unalloc_empty := I.unalloc_empty
      freed_empty := I.freed_empty
      handle_thread := fun t' x hx => by
        unfold gsSendShared at hx; dsimp only at hx
        by_cases hxo : x = o
        · subst hxo; simp only [↓reduceIte] at hx
          by_cases h1 : t' = t1
          · exact h1 ▸ ht1_mem
          · by_cases h2 : t' = t2
            · exact h2 ▸ ht2_mem
            · simp only [h1, h2, ↓reduceIte] at hx; exact I.handle_thread t' x hx
        · simp only [hxo, ↓reduceIte] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by
        unfold gsSendShared at hx; dsimp only at hx
        by_cases hxo : x = o
        · exact hxo ▸ ho_live
        · simp only [hxo, ↓reduceIte] at hx; exact I.handle_live t' x hx
      child_live := I.child_live
      ref_val_live := I.ref_val_live
      st_rc_exact := fun x own rc hx => by rw [htot_eq]; exact I.st_rc_exact x own rc hx
      mt_rc_exact := fun x rc hx => by rw [htot_eq]; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x own rc t' hx hp => by
        have hxo : x ≠ o := fun heq => by unfold gsSendShared at hx; dsimp only at hx; rw [← heq, hx] at hshared; cases hshared
        unfold gsSendShared at hp; dsimp only at hp; simp only [hxo, ↓reduceIte] at hp
        exact I.st_owner_only x own rc t' hx hp
      st_child_owner := I.st_child_owner
      st_ref_owner := I.st_ref_owner
      mt_closed := I.mt_closed }

/-- **Key Theorem (`graphInv_makeMutDemoteMt`, `engines/lean-obj/src/obj.rs:232-240`):**
    Proves that `Obj::make_mut`'s in-place demotion of an exclusively held MT object (`m_rc == -1`)
    back to single-threaded (`m_rc := +1`) preserves EVERY global invariant — including:
    - `st_owner_only`: by `exclusive_means_sole_handle`, NO other thread holds `o`;
    - `st_child_owner`: BEFORE demotion, `o` was `.mt 1`, so by `mt_closed`, NONE of `o`'s children is ST;
    - `mt_closed`: by `exclusive_means_sole_handle`, NO live parent (in particular NO MT/persistent/sticky
      parent!) points to `o`, so making `o` ST cannot break `mt_closed` for ANY parent!
    - `st_ref_owner`: by `exclusive_means_sole_handle`, NO ref cell points to `o`! -/
private theorem graphInv_makeMutDemoteMt {s : GraphState} (I : GraphInv s) {t o}
    (ht : 0 < s.handles t o) (hmt1 : (s.objs o).mode = .mt 1) :
    GraphInv (gsMakeMutDemoteMt t o s) := by
  have ⟨hto1, hother_t, hno_parent, hno_ref⟩ := exclusive_means_sole_handle I ht (Or.inr hmt1)
  have hlive_eq : ∀ x, ((gsMakeMutDemoteMt t o s).objs x).mode.isLive = (s.objs x).mode.isLive := by
    intro x; unfold gsMakeMutDemoteMt; dsimp only
    by_cases h : x = o
    · subst h; simp [upd_same, hmt1, ObjMode.isLive]
    · simp [upd_other _ _ _ _ h]
  have hcs_eq : ∀ x, ((gsMakeMutDemoteMt t o s).objs x).children = (s.objs x).children := by
    intro x; unfold gsMakeMutDemoteMt; dsimp only
    by_cases h : x = o <;> simp [h]
  have htot_eq : ∀ x, totalRefs (gsMakeMutDemoteMt t o s) x = totalRefs s x := fun x => by
    have hoc : objChildRefs (gsMakeMutDemoteMt t o s) x = objChildRefs s x :=
      listSum_map_congr (fun p _ => by rw [hlive_eq p, hcs_eq p])
    unfold totalRefs; rw [hoc]; rfl
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hlive_eq x])
      unalloc_empty := fun x hx => by
        rw [hcs_eq]; apply I.unalloc_empty
        by_cases h : x = o
        · subst h; simp [gsMakeMutDemoteMt, upd_same] at hx
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ h] at hx; exact hx
      freed_empty := fun x hx => by
        rw [hcs_eq]; apply I.freed_empty
        by_cases h : x = o
        · subst h; simp [gsMakeMutDemoteMt, upd_same] at hx
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ h] at hx; exact hx
      handle_thread := I.handle_thread
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by rw [hlive_eq]; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by rw [hlive_eq] at hp ⊢; rw [hcs_eq] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hlive_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x own rc hx => by
        rw [htot_eq]
        by_cases h : x = o
        · subst h; simp only [gsMakeMutDemoteMt, upd_same, ObjMode.st.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx; exact I.mt_rc_exact x 1 hmt1
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ h] at hx; exact I.st_rc_exact x own rc hx
      mt_rc_exact := fun x rc hx => by
        rw [htot_eq]
        by_cases h : x = o
        · subst h; simp [gsMakeMutDemoteMt, upd_same] at hx
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ h] at hx; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x own rc t' hx hp => by
        by_cases h : x = o
        · subst h; simp only [gsMakeMutDemoteMt, upd_same, ObjMode.st.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          by_cases htt : t' = t
          · exact htt
          · unfold gsMakeMutDemoteMt at hp; dsimp only at hp; have h0 := hother_t t' htt; omega
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ h] at hx; exact I.st_owner_only x own rc t' hx hp
      st_child_owner := fun p op rp c oc rc hp hm hc => by
        rw [hcs_eq] at hm
        by_cases hpo : p = o
        · subst hpo
          have hsh := I.mt_closed p c (by rw [hmt1]; rfl) hm
          by_cases hco : c = p
          · exact absurd hm (hco ▸ hno_parent p (by rw [hmt1]; rfl))
          · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ hco] at hc; rw [hc] at hsh; cases hsh
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ hpo] at hp
          have hco : c ≠ o := fun heq => hno_parent p (by rw [hp]; rfl) (heq ▸ hm)
          simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ hco] at hc
          exact I.st_child_owner p op rp c oc rc hp hm hc
      st_ref_owner := fun r x own rc hr hv hx => by
        have hxo : x ≠ o := fun heq => hno_ref r hr (heq ▸ hv)
        simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ hxo] at hx; exact I.st_ref_owner r x own rc hr hv hx
      mt_closed := fun p c hp hc => by
        rw [hcs_eq] at hc
        by_cases hpo : p = o
        · subst hpo; simp [gsMakeMutDemoteMt, upd_same, ObjMode.isSharedSafe] at hp
        · simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ hpo] at hp
          have hp_live : (s.objs p).mode.isLive = true := by
            cases hm : (s.objs p).mode <;> simp [hm, ObjMode.isSharedSafe, ObjMode.isLive] at hp ⊢
          have hco : c ≠ o := fun heq => hno_parent p hp_live (heq ▸ hc)
          simp only [gsMakeMutDemoteMt, upd_other _ _ _ _ hco]; exact I.mt_closed p c hp hc }

private theorem graphInv_updateExclusive {s : GraphState} (I : GraphInv s) {t o} {newCs : List ObjId}
    (ht : 0 < s.handles t o)
    (h1 : (∃ owner, (s.objs o).mode = .st owner 1) ∨ (s.objs o).mode = .mt 1)
    (h_no_self : o ∉ newCs)
    (h_avail : ∀ x, countIn x newCs ≤ s.handles t x + countIn x (s.objs o).children)
    (h_mt_ok : (s.objs o).mode = .mt 1 → ∀ c ∈ newCs, (s.objs c).mode.isSharedSafe = true) :
    GraphInv (gsUpdateExclusiveChildren t o newCs s) := by
  have ⟨hto1, hother_t, hno_parent, _⟩ := exclusive_means_sole_handle I ht h1
  have ht_mem : t ∈ s.activeThreads := I.handle_thread t o ht
  have ho_live : (s.objs o).mode.isLive = true := I.handle_live t o ht
  have ho_mem : o ∈ s.activeObjs := I.live_obj_mem o ho_live
  have hmode_eq : ∀ x, ((gsUpdateExclusiveChildren t o newCs s).objs x).mode = (s.objs x).mode := by
    intro x; unfold gsUpdateExclusiveChildren; dsimp only
    by_cases h : x = o <;> simp [h]
  have htot_eq : ∀ x, totalRefs (gsUpdateExclusiveChildren t o newCs s) x = totalRefs s x := by
    intro x
    have htr : threadRefs (gsUpdateExclusiveChildren t o newCs s) x + s.handles t x =
        threadRefs s x + (s.handles t x + countIn x (s.objs o).children - countIn x newCs) := by
      unfold threadRefs gsUpdateExclusiveChildren; dsimp only
      have h := listSum_map_single
        (f := fun t' => if t' = t then s.handles t x + countIn x (s.objs o).children - countIn x newCs else s.handles t' x)
        (g := fun t' => s.handles t' x) I.threads_nodup ht_mem (fun t' _ he => by simp [he])
      simp only [↓reduceIte] at h; exact h
    have hoc : objChildRefs (gsUpdateExclusiveChildren t o newCs s) x + countIn x (s.objs o).children =
        objChildRefs s x + countIn x newCs := by
      unfold objChildRefs gsUpdateExclusiveChildren; dsimp only
      have h := listSum_map_single
        (f := fun p => if (upd s.objs o { s.objs o with children := newCs } p).mode.isLive then
                         countIn x (upd s.objs o { s.objs o with children := newCs } p).children else 0)
        (g := fun p => if (s.objs p).mode.isLive then countIn x (s.objs p).children else 0)
        I.objs_nodup ho_mem (fun p _ he => by simp [upd_other _ _ _ _ he])
      simp only [upd_same, ho_live, ↓reduceIte] at h; exact h
    have hrc : refCellRefs (gsUpdateExclusiveChildren t o newCs s) x = refCellRefs s x := rfl
    have hav := h_avail x
    unfold totalRefs; omega
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := fun x hx => I.live_obj_mem x (by rwa [← hmode_eq x])
      unalloc_empty := fun x hx => by
        rw [hmode_eq] at hx
        have hne : x ≠ o := fun heq => by rw [← heq, hx] at ho_live; cases ho_live
        simp only [gsUpdateExclusiveChildren, upd_other _ _ _ _ hne]; exact I.unalloc_empty x hx
      freed_empty := fun x hx => by
        rw [hmode_eq] at hx
        have hne : x ≠ o := fun heq => by rw [← heq, hx] at ho_live; cases ho_live
        simp only [gsUpdateExclusiveChildren, upd_other _ _ _ _ hne]; exact I.freed_empty x hx
      handle_thread := fun t' x hx => by
        unfold gsUpdateExclusiveChildren at hx; dsimp only at hx
        by_cases htt : t' = t
        · exact htt ▸ ht_mem
        · simp only [htt, ↓reduceIte] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := I.alloc_ref_mem
      handle_live := fun t' x hx => by
        rw [hmode_eq]; unfold gsUpdateExclusiveChildren at hx; dsimp only at hx
        by_cases htt : t' = t
        · subst htt; simp only [↓reduceIte] at hx
          by_cases h1' : 0 < s.handles t' x
          · exact I.handle_live t' x h1'
          · have h2' : 0 < countIn x (s.objs o).children := by omega
            exact I.child_live o x ho_live ((countIn_pos_iff ..).mp h2')
        · simp only [htt, ↓reduceIte] at hx; exact I.handle_live t' x hx
      child_live := fun p c hp hc => by
        rw [hmode_eq] at hp ⊢
        by_cases hpo : p = o
        · subst hpo; simp only [gsUpdateExclusiveChildren, upd_same] at hc
          have hpos : 0 < countIn c newCs := (countIn_pos_iff ..).mpr hc
          have hav := h_avail c
          by_cases h1' : 0 < s.handles t c
          · exact I.handle_live t c h1'
          · have h2' : 0 < countIn c (s.objs p).children := by omega
            exact I.child_live p c ho_live ((countIn_pos_iff ..).mp h2')
        · simp only [gsUpdateExclusiveChildren, upd_other _ _ _ _ hpo] at hc; exact I.child_live p c hp hc
      ref_val_live := fun r x hr hv => by rw [hmode_eq]; exact I.ref_val_live r x hr hv
      st_rc_exact := fun x own rc hx => by rw [hmode_eq] at hx; rw [htot_eq]; exact I.st_rc_exact x own rc hx
      mt_rc_exact := fun x rc hx => by rw [hmode_eq] at hx; rw [htot_eq]; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x own rc t' hx hp => by
        rw [hmode_eq] at hx; unfold gsUpdateExclusiveChildren at hp; dsimp only at hp
        by_cases htt : t' = t
        · subst htt; simp only [↓reduceIte] at hp
          by_cases h1' : 0 < s.handles t' x
          · exact I.st_owner_only x own rc t' hx h1'
          · have h2' : 0 < countIn x (s.objs o).children := by omega
            have hm := (countIn_pos_iff ..).mp h2'
            rcases h1 with ⟨own_o, hst_o⟩ | hmt_o
            · exact (I.st_owner_only o own_o 1 t' hst_o ht).trans (I.st_child_owner o own_o 1 x own rc hst_o hm hx).symm
            · have hsh := I.mt_closed o x (by rw [hmt_o]; rfl) hm; rw [hx] at hsh; cases hsh
        · simp only [htt, ↓reduceIte] at hp; exact I.st_owner_only x own rc t' hx hp
      st_child_owner := fun p op rp c oc rc hp hm hc => by
        rw [hmode_eq] at hp hc
        by_cases hpo : p = o
        · subst hpo; simp only [gsUpdateExclusiveChildren, upd_same] at hm
          have hpos : 0 < countIn c newCs := (countIn_pos_iff ..).mpr hm
          have hav := h_avail c
          have ht_eq : t = op := I.st_owner_only p op rp t hp ht
          by_cases h1' : 0 < s.handles t c
          · exact (I.st_owner_only c oc rc t hc h1').symm.trans ht_eq
          · have h2' : 0 < countIn c (s.objs p).children := by omega
            exact I.st_child_owner p op rp c oc rc hp ((countIn_pos_iff ..).mp h2') hc
        · simp only [gsUpdateExclusiveChildren, upd_other _ _ _ _ hpo] at hm
          exact I.st_child_owner p op rp c oc rc hp hm hc
      st_ref_owner := fun r x own rc hr hv hx => by rw [hmode_eq] at hx; exact I.st_ref_owner r x own rc hr hv hx
      mt_closed := fun p c hp hc => by
        rw [hmode_eq] at hp ⊢
        by_cases hpo : p = o
        · subst hpo; simp only [gsUpdateExclusiveChildren, upd_same] at hc
          rcases h1 with ⟨own_o, hst_o⟩ | hmt_o
          · rw [hst_o] at hp; cases hp
          · exact h_mt_ok hmt_o c hc
        · simp only [gsUpdateExclusiveChildren, upd_other _ _ _ _ hpo] at hc; exact I.mt_closed p c hp hc }

private theorem graphInv_refTake {s : GraphState} (I : GraphInv s) {t r v}
    (ht_mem : t ∈ s.activeThreads) (hr : (s.refs r).allocated = true)
    (hval : (s.refs r).val = some v) (hown : (s.refs r).isMtRef = false → (s.refs r).owner = t) :
    GraphInv (gsRefTake t r v s) := by
  have hr_mem : r ∈ s.activeRefs := I.alloc_ref_mem r hr
  have hv_live : (s.objs v).mode.isLive = true := I.ref_val_live r v hr hval
  have htr := threadRefs_upd2_inc (s' := gsRefTake t r v s) I ht_mem rfl rfl
  have hrc : ∀ x, refCellRefs (gsRefTake t r v s) x + (if x = v then 1 else 0) = refCellRefs s x := by
    intro x
    have hsw : refCellRefs (gsRefTake t r v s) x +
        (if (s.refs r).allocated && ((s.refs r).val == some x) then 1 else 0) =
        refCellRefs s x +
        (if (upd s.refs r { s.refs r with val := none } r).allocated &&
            ((upd s.refs r { s.refs r with val := none } r).val == some x) then 1 else 0) :=
      listSum_map_single
        (f := fun r' => if (upd s.refs r { s.refs r with val := none } r').allocated &&
                           ((upd s.refs r { s.refs r with val := none } r').val == some x) then 1 else 0)
        (g := fun r' => if (s.refs r').allocated && ((s.refs r').val == some x) then 1 else 0)
        I.refs_nodup hr_mem (fun r' _ hne => by simp [upd_other _ _ _ _ hne])
    by_cases hxv : x = v
    · subst hxv; simp only [upd_same, hr, hval, BEq.refl, Bool.and_true, ↓reduceIte,
                            show (Option.none == some x) = false from rfl, Bool.and_false,
                            Bool.false_eq_true] at hsw ⊢
      omega
    · have hneq : (some v == some x) = false := by simp [Ne.symm hxv]
      simp only [upd_same, hr, hval, hneq, Bool.and_false, ↓reduceIte,
                 show (Option.none == some x) = false from rfl, hxv,
                 Bool.false_eq_true] at hsw ⊢
      omega
  have htot_eq : ∀ x, totalRefs (gsRefTake t r v s) x = totalRefs s x := fun x => by
    unfold totalRefs
    have h1 := htr x; have h2 := hrc x
    have h3 : objChildRefs (gsRefTake t r v s) x = objChildRefs s x := rfl
    omega
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := I.live_obj_mem
      unalloc_empty := I.unalloc_empty
      freed_empty := I.freed_empty
      handle_thread := fun t' x hx => by
        unfold gsRefTake at hx; dsimp only at hx
        by_cases h : t' = t ∧ x = v
        · exact h.1 ▸ ht_mem
        · have hne : t' ≠ t ∨ x ≠ v := if h1 : t' = t then Or.inr (fun h2 => h ⟨h1, h2⟩) else Or.inl h1
          rw [upd2_other _ _ _ _ _ _ hne] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := fun r' hr' => by
        by_cases h : r' = r
        · exact h ▸ hr_mem
        · simp only [gsRefTake, upd_other _ _ _ _ h] at hr'; exact I.alloc_ref_mem r' hr'
      handle_live := fun t' x hx => by
        unfold gsRefTake at hx; dsimp only at hx
        by_cases h : t' = t ∧ x = v
        · exact h.2 ▸ hv_live
        · have hne : t' ≠ t ∨ x ≠ v := if h1 : t' = t then Or.inr (fun h2 => h ⟨h1, h2⟩) else Or.inl h1
          rw [upd2_other _ _ _ _ _ _ hne] at hx; exact I.handle_live t' x hx
      child_live := I.child_live
      ref_val_live := fun r' x hr' hv' => by
        by_cases h : r' = r
        · subst h; simp [gsRefTake, upd_same] at hv'
        · simp only [gsRefTake, upd_other _ _ _ _ h] at hr' hv'; exact I.ref_val_live r' x hr' hv'
      st_rc_exact := fun x own rc hx => by rw [htot_eq]; exact I.st_rc_exact x own rc hx
      mt_rc_exact := fun x rc hx => by rw [htot_eq]; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x own rc t' hx hp => by
        unfold gsRefTake at hp; dsimp only at hp
        by_cases h : t' = t ∧ x = v
        · obtain ⟨rfl, rfl⟩ := h
          have ⟨hmtf, hown_r⟩ := I.st_ref_owner r x own rc hr hval hx
          exact (hown hmtf).symm.trans hown_r
        · have hne : t' ≠ t ∨ x ≠ v := if h1 : t' = t then Or.inr (fun h2 => h ⟨h1, h2⟩) else Or.inl h1
          rw [upd2_other _ _ _ _ _ _ hne] at hp; exact I.st_owner_only x own rc t' hx hp
      st_child_owner := I.st_child_owner
      st_ref_owner := fun r' x own rc hr' hv' hx => by
        by_cases h : r' = r
        · subst h; simp [gsRefTake, upd_same] at hv'
        · simp only [gsRefTake, upd_other _ _ _ _ h] at hr' hv' ⊢; exact I.st_ref_owner r' x own rc hr' hv' hx
      mt_closed := I.mt_closed }

private theorem graphInv_refPut {s : GraphState} (I : GraphInv s) {t r v}
    (hr : (s.refs r).allocated = true) (hv : 0 < s.handles t v)
    (hown : (s.refs r).isMtRef = false → (s.refs r).owner = t)
    (hmt_ok : (s.refs r).isMtRef = true → (s.objs v).mode.isSharedSafe = true) :
    GraphInv (gsRefPut t r v s) := by
  have ht_mem : t ∈ s.activeThreads := I.handle_thread t v hv
  have hr_mem : r ∈ s.activeRefs := I.alloc_ref_mem r hr
  have hv_live : (s.objs v).mode.isLive = true := I.handle_live t v hv
  have htot_eq : ∀ x, totalRefs (gsRefPut t r v s) x = totalRefs s x := by
    intro x
    have htr : threadRefs (gsRefPut t r v s) x + s.handles t x =
        threadRefs s x + ((s.handles t x + (if (s.refs r).val = some x then 1 else 0)) - (if x = v then 1 else 0)) := by
      unfold threadRefs gsRefPut; dsimp only
      have h := listSum_map_single
        (f := fun t' => if t' = t then (s.handles t x + (if (s.refs r).val = some x then 1 else 0)) - (if x = v then 1 else 0)
                        else s.handles t' x)
        (g := fun t' => s.handles t' x) I.threads_nodup ht_mem (fun t' _ he => by simp [he])
      simp only [↓reduceIte] at h; exact h
    have hrc : refCellRefs (gsRefPut t r v s) x + (if (s.refs r).val = some x then 1 else 0) =
        refCellRefs s x + (if x = v then 1 else 0) := by
      have h : refCellRefs (gsRefPut t r v s) x +
          (if (s.refs r).allocated && ((s.refs r).val == some x) then 1 else 0) =
          refCellRefs s x +
          (if (upd s.refs r { s.refs r with val := some v } r).allocated &&
              ((upd s.refs r { s.refs r with val := some v } r).val == some x) then 1 else 0) :=
        listSum_map_single
          (f := fun r' => if (upd s.refs r { s.refs r with val := some v } r').allocated &&
                             ((upd s.refs r { s.refs r with val := some v } r').val == some x) then 1 else 0)
          (g := fun r' => if (s.refs r').allocated && ((s.refs r').val == some x) then 1 else 0)
          I.refs_nodup hr_mem (fun r' _ he => by simp [upd_other _ _ _ _ he])
      simp only [upd_same, hr, Bool.true_and] at h
      have hbeq_v : (some v == some x) = decide (x = v) := by
        by_cases he : x = v <;> simp [he, Ne.symm]
      have hbeq_old : ((s.refs r).val == some x) = decide ((s.refs r).val = some x) := by
        cases ho : (s.refs r).val with
        | none => simp
        | some u => by_cases hu : u = x <;> simp [hu]
      rw [hbeq_v, hbeq_old] at h
      by_cases h1 : x = v <;> by_cases h2 : (s.refs r).val = some x <;>
        simp [h1, h2] at h ⊢ <;> omega
    have hoc : objChildRefs (gsRefPut t r v s) x = objChildRefs s x := rfl
    unfold totalRefs
    by_cases h1 : x = v <;> by_cases h2 : (s.refs r).val = some x <;>
      simp only [h1, h2, ↓reduceIte] at htr hrc
    · subst h1; omega
    · subst h1; omega
    · omega
    · omega
  refine
    { threads_nodup := I.threads_nodup
      objs_nodup := I.objs_nodup
      refs_nodup := I.refs_nodup
      live_obj_mem := I.live_obj_mem
      unalloc_empty := I.unalloc_empty
      freed_empty := I.freed_empty
      handle_thread := fun t' x hx => by
        unfold gsRefPut at hx; dsimp only at hx
        by_cases htt : t' = t
        · exact htt ▸ ht_mem
        · simp only [htt, ↓reduceIte] at hx; exact I.handle_thread t' x hx
      alloc_ref_mem := fun r' hr' => by
        by_cases h : r' = r
        · exact h ▸ hr_mem
        · simp only [gsRefPut, upd_other _ _ _ _ h] at hr'; exact I.alloc_ref_mem r' hr'
      handle_live := fun t' x hx => by
        unfold gsRefPut at hx; dsimp only at hx
        by_cases htt : t' = t
        · subst htt; simp only [↓reduceIte] at hx
          by_cases h1 : 0 < s.handles t' x
          · exact I.handle_live t' x h1
          · by_cases h2 : (s.refs r).val = some x
            · exact I.ref_val_live r x hr h2
            · simp [h2] at hx; omega
        · simp only [htt, ↓reduceIte] at hx; exact I.handle_live t' x hx
      child_live := I.child_live
      ref_val_live := fun r' x hr' hv' => by
        by_cases h : r' = r
        · subst h; simp only [gsRefPut, upd_same, Option.some.injEq] at hv'; exact hv' ▸ hv_live
        · simp only [gsRefPut, upd_other _ _ _ _ h] at hr' hv'; exact I.ref_val_live r' x hr' hv'
      st_rc_exact := fun x own rc hx => by rw [htot_eq]; exact I.st_rc_exact x own rc hx
      mt_rc_exact := fun x rc hx => by rw [htot_eq]; exact I.mt_rc_exact x rc hx
      st_owner_only := fun x own rc t' hx hp => by
        unfold gsRefPut at hp; dsimp only at hp
        by_cases htt : t' = t
        · subst htt; simp only [↓reduceIte] at hp
          by_cases h1 : 0 < s.handles t' x
          · exact I.st_owner_only x own rc t' hx h1
          · by_cases h2 : (s.refs r).val = some x
            · have ⟨hmtf, hown_r⟩ := I.st_ref_owner r x own rc hr h2 hx
              exact (hown hmtf).symm.trans hown_r
            · simp [h2] at hp; omega
        · simp only [htt, ↓reduceIte] at hp; exact I.st_owner_only x own rc t' hx hp
      st_child_owner := I.st_child_owner
      st_ref_owner := fun r' x own rc hr' hv' hx => by
        by_cases h : r' = r
        · subst h; simp only [gsRefPut, upd_same, Option.some.injEq] at hv' ⊢
          subst hv'
          cases hmtf : (s.refs r').isMtRef with
          | true => have hsh := hmt_ok hmtf; unfold gsRefPut at hx; dsimp only at hx; rw [hx] at hsh; cases hsh
          | false => exact ⟨rfl, (hown hmtf).trans (I.st_owner_only v own rc t hx hv)⟩
        · simp only [gsRefPut, upd_other _ _ _ _ h] at hr' hv' ⊢; exact I.st_ref_owner r' x own rc hr' hv' hx
      mt_closed := I.mt_closed }

theorem graphInv_step {s s' : GraphState} (I : GraphInv s) (hst : GraphStep s s') : GraphInv s' := by
  cases hst with
  | inc _ _ ht => exact graphInv_inc I ht
  | decNonLast _ _ ht hn => exact graphInv_decNonLast I ht hn
  | decLastFree _ _ ht h1 => exact graphInv_decLastFree I ht h1
  | allocSt _ _ _ ht ho hcs => exact graphInv_allocSt I ht ho hcs
  | markMtSet _ _ hst hcl => exact graphInv_markMtSet I hst hcl
  | freezeSticky _ _ hmt => exact graphInv_freezeSticky I hmt
  | markPersistentSet _ _ hst hcl => exact graphInv_markPersistentSet I hst hcl
  | sendShared _ _ _ hne ht2 ht1 hsh => exact graphInv_sendShared I hne ht2 ht1 hsh
  | makeMutDemoteMt _ _ ht hmt1 => exact graphInv_makeMutDemoteMt I ht hmt1
  | updateExclusive _ _ _ ht h1 hns hav hmt => exact graphInv_updateExclusive I ht h1 hns hav hmt
  | refTake _ _ _ ht hr hv ho => exact graphInv_refTake I ht hr hv ho
  | refPut _ _ _ hr hv ho hmt => exact graphInv_refPut I hr hv ho hmt

theorem graphInv_reachable {threads : List ThreadId} {s : GraphState}
    (hnd : threads.Nodup) (hr : GraphReach threads s) : GraphInv s := by
  induction hr with
  | init => exact graphInv_init hnd
  | step _ hst ih => exact graphInv_step ih hst

/-- An object `o` that the thread `t` makes of the shared objects `cs`, one of its references each, and that has the count -1 from its first
    moment (`build_maps` with `Life::Shared`, `engines/slean-olean-abi/src/import.rs`: a map's cell, its array of buckets, its pair of
    size and array). The array is begun before its cells, and one thread puts these in, which may be another than the one that made it. Nobody looks
    at its count until that one has ended: so it's as if it were made then, of the cells that it hands over (`sendShared`). It has the count -2, with
    one more reference that was taken at once (`inc`): the one of the memory in which the maps lie (`MapsTogether.lean`). -/
def gsAllocShared (t : ThreadId) (o : ObjId) (cs : List ObjId) (s : GraphState) : GraphState :=
  { gsAllocSt t o cs s with objs := upd s.objs o { mode := .mt 1, children := cs } }

/-- The count that it begins with is the one that `lean_mark_mt` would have written. -/
theorem shared_begins_with_minus_one : markMtWord 1 = RC_MOD - 1 := by decide

/-- **Theorem 3.0 (`shared_at_once`):** it's the same as making it (`allocSt`) and then marking it (`markMtSet`), if all that it holds is
    shared. So every theorem here holds of runs that do so. (That what it holds is shared is what the code asks: names and constants that are
    never freed, whose module's data isn't counted, and cells that were made so before.) -/
theorem shared_at_once {s : GraphState} {t o : Nat} {cs : List ObjId}
    (ht : t ∈ s.activeThreads) (ho : (s.objs o).mode = .unalloc) (hcs : ∀ c, countIn c cs ≤ s.handles t c)
    (shared : ∀ c ∈ cs, (s.objs c).mode.isSharedSafe = true) :
    ∃ s', GraphStep s s' ∧ GraphStep s' (gsAllocShared t o cs s) := by
  refine ⟨gsAllocSt t o cs s, .allocSt t o cs ht ho hcs, ?_⟩
  have same : gsAllocShared t o cs s = gsMarkMtSet (fun x => decide (x = o)) (gsAllocSt t o cs s) := by
    have objs : upd s.objs o { mode := .mt 1, children := cs } = (gsMarkMtSet (fun x => decide (x = o)) (gsAllocSt t o cs s)).objs := by
      funext x
      by_cases h : x = o
      · subst h; simp [gsMarkMtSet, gsAllocSt]
      · simp [gsMarkMtSet, gsAllocSt, h]
    unfold gsAllocShared
    rw [objs]
    rfl
  rw [same]
  refine .markMtSet t _ (fun x h => ?_) (fun p c h hc => ?_)
  · have h := of_decide_eq_true h; subst h; exact ⟨1, by simp [gsAllocSt]⟩
  · have h := of_decide_eq_true h; subst h
    have hc : c ∈ cs := by simpa [gsAllocSt] using hc
    have new : c ≠ p := fun e => by have := shared c hc; rw [e, ho] at this; cases this
    exact .inr (by simpa [gsAllocSt, new] using shared c hc)

/-- **Theorem 3.1 (`hybrid_rc_no_dangling_or_uaf`):**
    In every reachable state of the hybrid ST/MT/Persistent/Sticky runtime, EVERY owned thread
    handle, EVERY child slot of a live object, and EVERY allocated ref cell points to a LIVE
    object (never `.unalloc`, never `.freed`), and every counted (`st` or `mt`) object's `rc`
    equals its EXACT positive reference count `totalRefs s o ≥ 1`. -/
theorem hybrid_rc_no_dangling_or_uaf {threads : List ThreadId} {s : GraphState}
    (hnd : threads.Nodup) (hr : GraphReach threads s) :
    (∀ t o, 0 < s.handles t o → (s.objs o).mode.isLive = true) ∧
    (∀ p c, (s.objs p).mode.isLive = true → c ∈ (s.objs p).children → (s.objs c).mode.isLive = true) ∧
    (∀ r o, (s.refs r).allocated = true → (s.refs r).val = some o → (s.objs o).mode.isLive = true) ∧
    (∀ o own rc, (s.objs o).mode = .st own rc → 0 < rc ∧ rc = totalRefs s o) ∧
    (∀ o rc, (s.objs o).mode = .mt rc → 0 < rc ∧ rc = totalRefs s o) := by
  have I := graphInv_reachable hnd hr
  exact ⟨I.handle_live, I.child_live, I.ref_val_live, I.st_rc_exact, I.mt_rc_exact⟩

/-- **Theorem 3.2 (`hybrid_rc_st_thread_locality_and_mt_closedness`):**
    In every reachable state (including after arbitrary `Obj::make_mut` `-1 -> +1` demotions,
    `lean_mark_mt`, `freeze_shared`, `Shared` cross-thread handoffs, and `ST.Ref` operations):
    1. Only its owning thread EVER holds handles to an ST object (non-atomic `m_rc` updates are
       completely race-free);
    2. No shared-safe (`mt`, `persistent`, or `sticky`) object EVER points to an ST child;
    3. No MT ref cell EVER holds an ST object;
    4. Any thread holding a handle to an object with `rc = 1` (either `.st owner 1` OR `.mt 1`)
       is its SOLE owner across all threads, heap objects, and ref cells (`make_mut` safety). -/
theorem hybrid_rc_st_thread_locality_and_mt_closedness {threads : List ThreadId} {s : GraphState}
    (hnd : threads.Nodup) (hr : GraphReach threads s) :
    (∀ o own rc t, (s.objs o).mode = .st own rc → 0 < s.handles t o → t = own) ∧
    (∀ p c, (s.objs p).mode.isSharedSafe = true → c ∈ (s.objs p).children →
      (s.objs c).mode.isSharedSafe = true) ∧
    (∀ r o own rc, (s.refs r).allocated = true → (s.refs r).val = some o →
      (s.objs o).mode = .st own rc → (s.refs r).isMtRef = false ∧ (s.refs r).owner = own) ∧
    (∀ t o, 0 < s.handles t o →
      ((∃ own, (s.objs o).mode = .st own 1) ∨ (s.objs o).mode = .mt 1) →
      s.handles t o = 1 ∧ (∀ t', t' ≠ t → s.handles t' o = 0) ∧
      (∀ p, (s.objs p).mode.isLive = true → o ∉ (s.objs p).children) ∧
      (∀ r, (s.refs r).allocated = true → (s.refs r).val ≠ some o)) := by
  have I := graphInv_reachable hnd hr
  exact ⟨I.st_owner_only, I.mt_closed, I.st_ref_owner, fun _ _ ht h1 => exclusive_means_sole_handle I ht h1⟩

-- ============================================================================
-- PART 4: Parametric `Session` Lifecycle & Global-Cell COW Isolation (`session.rs`)
-- ============================================================================

abbrev SessionId := Nat
abbrev CellId := Nat
abbrev Val := Nat
abbrev STaskId := Nat

/-- Lifecycle status of a `Session` (`session.rs:156-216, 424-440`). -/
inductive SessStatus where
  | unalloc | active | dropped
  deriving DecidableEq, Repr

/-- Ownership class of a reference cell (`session.rs:26, 137-153, 368-388`). -/
inductive CellKind where
  | unalloc
  | pristinePending (val : Val)           -- created during `tracking()`, before `freeze()`
  | globalFrozen (pristineVal : Val)      -- marked `GLOBAL_CELL` by `freeze()`, immutable under sessions
  | sessionCow (sid : SessionId) (glob : CellId) (val : Val) -- `Session::cells[glob]` private COW copy
  | localCell (val : Val)                 -- ordinary post-pristine local cell
  | freed
  deriving DecidableEq, Repr

structure SessionRec where
  status      : SessStatus
  cowOf       : CellId → Option CellId    -- `Session::cells`: global cell -> private COW cell
  tasks       : Nat                       -- `Session::tasks` count of live tasks
  interrupted : Bool                      -- `Session::interrupted`
  exitCode    : Option Int                -- `Session::exit` (first exit code kept)

structure ThreadRec where
  boundStack     : List (Option SessionId) -- stack of `Bound` guards; `head?` joined with `Option.join` = current session
  threadTracking : Bool                    -- `THREAD_TRACKING` TLS (`run_pristine_tracking`)

def ThreadRec.currentSession (tr : ThreadRec) : Option SessionId :=
  match tr.boundStack with
  | [] => none
  | cur :: _ => cur

structure SessState where
  globalTracking : Bool                   -- `TRACKING` (`enable()` -> `freeze()`)
  initLockHeldBy : Option ThreadId        -- `PRISTINE_TRACK_LOCK` (`run_pristine_tracking` serializer)
  nextId         : Nat                    -- `NEXT_ID` (starts at 1; session IDs are `1 .. nextId - 1`)
  freedCount     : Nat                    -- `FREED`
  sessions       : SessionId → SessionRec
  cells          : CellId → CellKind
  threads        : ThreadId → ThreadRec
  taskSession    : STaskId → Option SessionId -- sharded `TASKS` map

def initSessionRec : SessionRec :=
  { status := .unalloc, cowOf := fun _ => none, tasks := 0, interrupted := false, exitCode := none }

def initThreadRec : ThreadRec :=
  { boundStack := [], threadTracking := false }

/-- Initial state right after `session::enable()` (`TRACKING = true`, `NEXT_ID = 1`, `FREED = 0`). -/
def initSessState : SessState :=
  { globalTracking := true
    initLockHeldBy := none
    nextId         := 1
    freedCount     := 0
    sessions       := fun _ => initSessionRec
    cells          := fun _ => .unalloc
    threads        := fun _ => initThreadRec
    taskSession    := fun _ => none }

/-- Exact `session::tracking()` predicate (`session.rs:86-90`). -/
def sessTracking (s : SessState) (th : ThreadId) : Bool :=
  s.globalTracking || (s.initLockHeldBy.isSome && (s.threads th).threadTracking)

/-- Exact `session::cell_of(r)` dispatch (`session.rs:508-521`). -/
def cellOf (s : SessState) (th : ThreadId) (r : CellId) : Option CellId :=
  match s.cells r with
  | .globalFrozen _ =>
    match (s.threads th).currentSession with
    | some sid => (s.sessions sid).cowOf r
    | none => some r
  | _ => some r

-- Transitions of `session.rs`:

/-- Create a cell during startup pristine tracking (`lean_st_mk_ref` while `TRACKING = true`). -/
def ssMkPristineCell (c : CellId) (v : Val) (s : SessState) : SessState :=
  { s with cells := upd s.cells c (.pristinePending v) }

/-- `session::freeze()` (`session.rs:140-153`): turns off `TRACKING` and freezes every
    `pristinePending v` cell into `globalFrozen v` (`m_other |= GLOBAL_CELL; lean_mark_mt`). -/
def ssFreeze (s : SessState) : SessState :=
  { s with
    globalTracking := false
    cells := fun c =>
      match s.cells c with
      | .pristinePending v => .globalFrozen v
      | other => other }

/-- `run_pristine_tracking` enter (`session.rs:115-128`): acquires `PRISTINE_TRACK_LOCK`,
    pushes `Bound::new(None)` onto `th`, and sets `THREAD_TRACKING = true` on `th` ONLY. -/
def ssEnterPristineTrack (th : ThreadId) (s : SessState) : SessState :=
  let tr := s.threads th
  { s with
    initLockHeldBy := some th
    threads := upd s.threads th { boundStack := none :: tr.boundStack, threadTracking := true } }

/-- `run_pristine_tracking` exit (`session.rs:119-124`): resets `THREAD_TRACKING = false`,
    pops `Bound`, and releases `PRISTINE_TRACK_LOCK`. -/
def ssExitPristineTrack (th : ThreadId) (s : SessState) : SessState :=
  let tr := s.threads th
  { s with
    initLockHeldBy := none
    threads := upd s.threads th { boundStack := tr.boundStack.tail, threadTracking := false } }

/-- `Session::new()` (`session.rs:193-216`): allocates fresh unique `sid = s.nextId ≥ 1`. -/
def ssNewSession (s : SessState) : SessState :=
  let sid := s.nextId
  { s with
    nextId := sid + 1
    sessions := upd s.sessions sid { initSessionRec with status := .active } }

/-- `Bound::new(Some sid)` / `Session::run` / `task_enter` (`session.rs:395, 446, 611`). -/
def ssBindPush (th : ThreadId) (sid : Option SessionId) (s : SessState) : SessState :=
  let tr := s.threads th
  { s with threads := upd s.threads th { tr with boundStack := sid :: tr.boundStack } }

/-- `Bound::drop` (`session.rs:455-460`). -/
def ssBindPop (th : ThreadId) (s : SessState) : SessState :=
  let tr := s.threads th
  { s with threads := upd s.threads th { tr with boundStack := tr.boundStack.tail } }

/-- `Session::cell` first-use COW materialization (`session.rs:368-388`):
    allocates fresh cell `c` initialized to global cell `g`'s frozen `pristineVal`,
    owned exclusively by `sid` (`cowOf g = some c`). -/
def ssMaterializeCow (sid : SessionId) (g c : CellId) (v : Val) (s : SessState) : SessState :=
  let sr := s.sessions sid
  { s with
    cells := upd s.cells c (.sessionCow sid g v)
    sessions := upd s.sessions sid { sr with cowOf := upd sr.cowOf g (some c) } }

/-- Session write through `cell_of(g)` (`lean_st_ref_put` / `swap`, `object.rs:1425`):
    mutates ONLY the bound session's private COW copy `c`, NEVER the global cell `g`! -/
def ssWriteSessionCow (sid : SessionId) (g c : CellId) (newVal : Val) (s : SessState) : SessState :=
  { s with cells := upd s.cells c (.sessionCow sid g newVal) }

/-- `Session::interrupt` (`session.rs:226-228`). -/
def ssInterrupt (sid : SessionId) (s : SessState) : SessState :=
  { s with sessions := upd s.sessions sid { s.sessions sid with interrupted := true } }

/-- `session::end_by_exit` (`session.rs:537-551`): keeps first exit code and interrupts ONLY `sid`. -/
def ssEndByExit (sid : SessionId) (code : Int) (s : SessState) : SessState :=
  let sr := s.sessions sid
  { s with
    sessions := upd s.sessions sid
      { sr with
        exitCode := match sr.exitCode with | some old => some old | none => some code
        interrupted := true } }

/-- `session::task_created` (`session.rs:584-595`): binds fresh task `tid` to `sid` and increments `sid.tasks`. -/
def ssTaskCreated (sid : SessionId) (tid : STaskId) (s : SessState) : SessState :=
  let sr := s.sessions sid
  { s with
    sessions := upd s.sessions sid { sr with tasks := sr.tasks + 1 }
    taskSession := upd s.taskSession tid (some sid) }

/-- `session::task_finished` (`session.rs:669-674`): removes `tid` from `TASKS` and decrements `sid.tasks`. -/
def ssTaskFinished (sid : SessionId) (tid : STaskId) (s : SessState) : SessState :=
  let sr := s.sessions sid
  { s with
    sessions := upd s.sessions sid { sr with tasks := sr.tasks - 1 }
    taskSession := upd s.taskSession tid none }

/-- `Session::drop` (`session.rs:424-440`): allowed ONLY when NO thread holds `Arc<Session>`
    on its `boundStack` and NO task holds `Arc<Session>` in `TASKS` (`tasks = 0`); frees
    EVERY private COW cell of `sid` and increments `FREED`. -/
def ssDropSession (sid : SessionId) (s : SessState) : SessState :=
  { s with
    freedCount := s.freedCount + 1
    sessions := upd s.sessions sid { s.sessions sid with status := .dropped, cowOf := fun _ => none }
    cells := fun c =>
      match s.cells c with
      | .sessionCow sid' _ _ => if sid' = sid then .freed else s.cells c
      | other => other }

inductive SessStep : SessState → SessState → Prop where
  | mkPristineCell (th : ThreadId) (c : CellId) (v : Val) {s}
      (htrack : sessTracking s th = true)
      (hunalloc : s.cells c = .unalloc) :
      SessStep s (ssMkPristineCell c v s)
  | freeze {s} :
      SessStep s (ssFreeze s)
  | enterPristineTrack (th : ThreadId) {s}
      (hfree : s.initLockHeldBy = none)
      (hglobal : s.globalTracking = false) :
      SessStep s (ssEnterPristineTrack th s)
  | exitPristineTrack (th : ThreadId) {s}
      (hheld : s.initLockHeldBy = some th)
      (hhead : (s.threads th).boundStack.head? = some none) :
      SessStep s (ssExitPristineTrack th s)
  | newSession {s}
      (hfrozen : s.globalTracking = false) :
      SessStep s (ssNewSession s)
  | bindPush (th : ThreadId) (msid : Option SessionId) {s}
      (hactive : ∀ sid, msid = some sid → (s.sessions sid).status = .active)
      (hnot_init : s.initLockHeldBy ≠ some th) :
      SessStep s (ssBindPush th msid s)
  | bindPop (th : ThreadId) {s}
      (hnot_init : s.initLockHeldBy ≠ some th) :
      SessStep s (ssBindPop th s)
  | materializeCow (th : ThreadId) (sid : SessionId) (g c : CellId) (v : Val) {s}
      (hbound : (s.threads th).currentSession = some sid)
      (hglob : s.cells g = .globalFrozen v)
      (hnone : (s.sessions sid).cowOf g = none)
      (hfresh : s.cells c = .unalloc) :
      SessStep s (ssMaterializeCow sid g c v s)
  | writeSessionCow (th : ThreadId) (sid : SessionId) (g c : CellId) (newVal : Val) {s}
      (hbound : (s.threads th).currentSession = some sid)
      (hglob : ∃ v0, s.cells g = .globalFrozen v0)
      (hcow : (s.sessions sid).cowOf g = some c) :
      SessStep s (ssWriteSessionCow sid g c newVal s)
  | interrupt (sid : SessionId) {s}
      (hact : (s.sessions sid).status = .active) :
      SessStep s (ssInterrupt sid s)
  | endByExit (th : ThreadId) (sid : SessionId) (code : Int) {s}
      (hbound : (s.threads th).currentSession = some sid) :
      SessStep s (ssEndByExit sid code s)
  | taskCreated (th : ThreadId) (sid : SessionId) (tid : STaskId) {s}
      (hbound : (s.threads th).currentSession = some sid)
      (hfresh : s.taskSession tid = none) :
      SessStep s (ssTaskCreated sid tid s)
  | taskFinished (sid : SessionId) (tid : STaskId) {s}
      (hmem : s.taskSession tid = some sid) :
      SessStep s (ssTaskFinished sid tid s)
  | dropSession (sid : SessionId) {s}
      (hact : (s.sessions sid).status = .active)
      (hno_threads : ∀ th, some sid ∉ (s.threads th).boundStack)
      (hno_tasks : ∀ tid, s.taskSession tid ≠ some sid) :
      SessStep s (ssDropSession sid s)

inductive SessReach : SessState → Prop where
  | init : SessReach initSessState
  | step {s s'} : SessReach s → SessStep s s' → SessReach s'

/-- Global isolation & lifecycle invariant of `session.rs` (`spec 044`). -/
structure SessInv (s : SessState) : Prop where
  nextId_pos       : 1 ≤ s.nextId
  -- Every allocated session ID is in `[1, nextId)`, and `freedCount ≤ nextId - 1`.
  id_bounds        : ∀ sid, (s.sessions sid).status ≠ .unalloc → 1 ≤ sid ∧ sid < s.nextId
  global_no_sess   : s.globalTracking = true → s.nextId = 1 ∧ s.initLockHeldBy = none
  -- Thread-scoped pristine tracking: ONLY the lock holder has `threadTracking = true`, and it is unbound!
  track_exclusive  : ∀ th, (s.threads th).threadTracking = true ↔ s.initLockHeldBy = some th
  track_unbound    : ∀ th, s.initLockHeldBy = some th → (s.threads th).currentSession = none
  -- Every bound session on ANY thread's stack AND every task's session is `.active` (never `.dropped`).
  bound_active     : ∀ th sid, some sid ∈ (s.threads th).boundStack → (s.sessions sid).status = .active
  task_active      : ∀ tid sid, s.taskSession tid = some sid → (s.sessions sid).status = .active
  -- COW map integrity:
  -- 1. If `sid.cowOf g = some c`, then `sid` is active, `g` is `globalFrozen`, and `c` is `sessionCow sid g _`.
  cow_valid        : ∀ sid g c, (s.sessions sid).cowOf g = some c →
                       (s.sessions sid).status = .active ∧
                       (∃ v0, s.cells g = .globalFrozen v0) ∧
                       (∃ v, s.cells c = .sessionCow sid g v)
  -- 2. Every live `sessionCow sid g _` cell belongs to an active session and matches `sid.cowOf g = some c`.
  cow_back         : ∀ c sid g v, s.cells c = .sessionCow sid g v →
                       (s.sessions sid).status = .active ∧ (s.sessions sid).cowOf g = some c
  -- 3. Dropped sessions hold zero COW cells.
  dropped_clean    : ∀ sid g, (s.sessions sid).status = .dropped → (s.sessions sid).cowOf g = none

private theorem sessInv_init : SessInv initSessState where
  nextId_pos := Nat.one_pos
  id_bounds := fun _ h => absurd rfl h
  global_no_sess := fun _ => ⟨rfl, rfl⟩
  track_exclusive := fun _ => by simp [initSessState, initThreadRec]
  track_unbound := fun _ h => by cases h
  bound_active := fun _ _ hm => by cases hm
  task_active := fun _ _ h => by cases h
  cow_valid := fun _ _ _ h => by cases h
  cow_back := fun _ _ _ _ h => by cases h
  dropped_clean := fun _ _ h => by cases h

private theorem sessInv_step {s s' : SessState} (I : SessInv s) (hst : SessStep s s') : SessInv s' := by
  cases hst with
  | mkPristineCell th c v htrack hun =>
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds, global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := I.bound_active, task_active := I.task_active
        cow_valid := fun sid g c' hc => by
          have ⟨h1, ⟨v0, hg⟩, ⟨v1, hc'⟩⟩ := I.cow_valid sid g c' hc
          have hgc : g ≠ c := fun heq => by rw [heq, hun] at hg; cases hg
          have hcc : c' ≠ c := fun heq => by rw [heq, hun] at hc'; cases hc'
          exact ⟨h1, ⟨v0, by simp [ssMkPristineCell, upd_other _ _ _ _ hgc, hg]⟩,
                 ⟨v1, by simp [ssMkPristineCell, upd_other _ _ _ _ hcc, hc']⟩⟩
        cow_back := fun c' sid g v' hc => by
          by_cases h : c' = c
          · subst h; simp [ssMkPristineCell, upd_same] at hc
          · simp only [ssMkPristineCell, upd_other _ _ _ _ h] at hc; exact I.cow_back c' sid g v' hc
        dropped_clean := I.dropped_clean }
  | freeze =>
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds
        global_no_sess := fun h => by simp [ssFreeze] at h
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := I.bound_active, task_active := I.task_active
        cow_valid := fun sid g c hc => by
          have ⟨h1, ⟨v0, hg⟩, ⟨v1, hc'⟩⟩ := I.cow_valid sid g c hc
          exact ⟨h1, ⟨v0, by simp [ssFreeze, hg]⟩, ⟨v1, by simp [ssFreeze, hc']⟩⟩
        cow_back := fun c sid g v hc => by
          unfold ssFreeze at hc; dsimp only at hc
          cases hcc : s.cells c with
          | sessionCow sid' g' v' =>
            simp only [hcc, CellKind.sessionCow.injEq] at hc
            obtain ⟨rfl, rfl, rfl⟩ := hc; exact I.cow_back c sid' g' v' hcc
          | _ => simp [hcc] at hc
        dropped_clean := I.dropped_clean }
  | enterPristineTrack th hfree hglob =>
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds
        global_no_sess := fun h => by simp [ssEnterPristineTrack, hglob] at h
        track_exclusive := fun th' => by
          by_cases h : th' = th
          · subst h; simp [ssEnterPristineTrack, upd_same]
          · simp only [ssEnterPristineTrack, upd_other _ _ _ _ h, Option.some.injEq, Ne.symm h, iff_false]
            intro ht; have := (I.track_exclusive th').mp ht; rw [hfree] at this; cases this
        track_unbound := fun th' heq => by
          simp only [ssEnterPristineTrack, Option.some.injEq] at heq
          subst heq; simp [ssEnterPristineTrack, upd_same, ThreadRec.currentSession]
        bound_active := fun th' sid hm => by
          by_cases h : th' = th
          · subst h; simp only [ssEnterPristineTrack, upd_same, List.mem_cons, reduceCtorEq, false_or] at hm
            exact I.bound_active th' sid hm
          · simp only [ssEnterPristineTrack, upd_other _ _ _ _ h] at hm; exact I.bound_active th' sid hm
        task_active := I.task_active, cow_valid := I.cow_valid
        cow_back := I.cow_back, dropped_clean := I.dropped_clean }
  | exitPristineTrack th hheld hhead =>
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds
        global_no_sess := fun h => by have := (I.global_no_sess h).2; rw [hheld] at this; cases this
        track_exclusive := fun th' => by
          by_cases h : th' = th
          · subst h; simp [ssExitPristineTrack, upd_same]
          · simp only [ssExitPristineTrack, upd_other _ _ _ _ h, reduceCtorEq, iff_false]
            intro ht; have := (I.track_exclusive th').mp ht; rw [hheld] at this; cases this; exact h rfl
        track_unbound := fun _ h => by simp [ssExitPristineTrack] at h
        bound_active := fun th' sid hm => by
          by_cases h : th' = th
          · subst h; simp only [ssExitPristineTrack, upd_same] at hm
            cases hst' : (s.threads th').boundStack with
            | nil => rw [hst'] at hm; cases hm
            | cons hd tl => rw [hst'] at hm; exact I.bound_active th' sid (by rw [hst']; exact List.mem_cons_of_mem hd hm)
          · simp only [ssExitPristineTrack, upd_other _ _ _ _ h] at hm; exact I.bound_active th' sid hm
        task_active := I.task_active, cow_valid := I.cow_valid
        cow_back := I.cow_back, dropped_clean := I.dropped_clean }
  | newSession hfrozen =>
    have hfresh : (s.sessions s.nextId).status = .unalloc := by
      cases hs : (s.sessions s.nextId).status with
      | unalloc => rfl
      | active | dropped => obtain ⟨_, hlt⟩ := I.id_bounds s.nextId (by rw [hs]; decide); exact absurd hlt (Nat.lt_irrefl _)
    refine
      { nextId_pos := by dsimp only [ssNewSession]; have := I.nextId_pos; omega
        id_bounds := fun sid hne => by
          dsimp only [ssNewSession]
          by_cases h : sid = s.nextId
          · subst h; have h1 := I.nextId_pos; exact ⟨h1, Nat.lt_succ_self _⟩
          · simp only [ssNewSession, upd_other _ _ _ _ h] at hne
            obtain ⟨h1, h2⟩ := I.id_bounds sid hne; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
        global_no_sess := fun h => by simp [ssNewSession, hfrozen] at h
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th sid hm => by
          have ha := I.bound_active th sid hm
          have hne : sid ≠ s.nextId := fun heq => by rw [heq, hfresh] at ha; cases ha
          simp [ssNewSession, upd_other _ _ _ _ hne, ha]
        task_active := fun tid sid hm => by
          have ha := I.task_active tid sid hm
          have hne : sid ≠ s.nextId := fun heq => by rw [heq, hfresh] at ha; cases ha
          simp [ssNewSession, upd_other _ _ _ _ hne, ha]
        cow_valid := fun sid g c hc => by
          by_cases h : sid = s.nextId
          · subst h; simp [ssNewSession, upd_same, initSessionRec] at hc
          · simp only [ssNewSession, upd_other _ _ _ _ h] at hc ⊢; exact I.cow_valid sid g c hc
        cow_back := fun c sid g v hc => by
          have ⟨ha, hcw⟩ := I.cow_back c sid g v hc
          have hne : sid ≠ s.nextId := fun heq => by rw [heq, hfresh] at ha; cases ha
          simp [ssNewSession, upd_other _ _ _ _ hne, ha, hcw]
        dropped_clean := fun sid g hd => by
          by_cases h : sid = s.nextId
          · subst h; simp [ssNewSession, upd_same] at hd
          · simp only [ssNewSession, upd_other _ _ _ _ h] at hd ⊢; exact I.dropped_clean sid g hd }
  | bindPush th msid hact hnot_init =>
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds, global_no_sess := I.global_no_sess
        track_exclusive := fun th' => by
          by_cases h : th' = th <;> simp [ssBindPush, h, I.track_exclusive]
        track_unbound := fun th' heq => by
          have hne : th' ≠ th := fun h => hnot_init (h ▸ heq)
          simp only [ssBindPush, upd_other _ _ _ _ hne]; exact I.track_unbound th' heq
        bound_active := fun th' sid hm => by
          by_cases h : th' = th
          · subst h; simp only [ssBindPush, upd_same, List.mem_cons] at hm
            rcases hm with heq | htl
            · exact hact sid heq.symm
            · exact I.bound_active th' sid htl
          · simp only [ssBindPush, upd_other _ _ _ _ h] at hm; exact I.bound_active th' sid hm
        task_active := I.task_active, cow_valid := I.cow_valid
        cow_back := I.cow_back, dropped_clean := I.dropped_clean }
  | bindPop th hnot_init =>
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds, global_no_sess := I.global_no_sess
        track_exclusive := fun th' => by
          by_cases h : th' = th <;> simp [ssBindPop, h, I.track_exclusive]
        track_unbound := fun th' heq => by
          have hne : th' ≠ th := fun h => hnot_init (h ▸ heq)
          simp only [ssBindPop, upd_other _ _ _ _ hne]; exact I.track_unbound th' heq
        bound_active := fun th' sid hm => by
          by_cases h : th' = th
          · subst h; simp only [ssBindPop, upd_same] at hm
            cases hst' : (s.threads th').boundStack with
            | nil => rw [hst'] at hm; cases hm
            | cons hd tl => rw [hst'] at hm; exact I.bound_active th' sid (by rw [hst']; exact List.mem_cons_of_mem hd hm)
          · simp only [ssBindPop, upd_other _ _ _ _ h] at hm; exact I.bound_active th' sid hm
        task_active := I.task_active, cow_valid := I.cow_valid
        cow_back := I.cow_back, dropped_clean := I.dropped_clean }
  | materializeCow th sid g c v hbound hglob hnone hfresh =>
    have hmem_sid : some sid ∈ (s.threads th).boundStack := by
      unfold ThreadRec.currentSession at hbound
      cases hst' : (s.threads th).boundStack with
      | nil => rw [hst'] at hbound; cases hbound
      | cons hd tl => rw [hst'] at hbound; subst hbound; exact List.mem_cons_self ..
    have hsid_act : (s.sessions sid).status = .active := I.bound_active th sid hmem_sid
    have hgc : g ≠ c := fun heq => by rw [heq, hfresh] at hglob; cases hglob
    have hstat_eq : ∀ id, ((ssMaterializeCow sid g c v s).sessions id).status = (s.sessions id).status := by
      intro id; by_cases h : id = sid <;> simp [ssMaterializeCow, h]
    refine
      { nextId_pos := I.nextId_pos
        id_bounds := fun id hne => I.id_bounds id (by rwa [← hstat_eq id])
        global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th' id hm => by rw [hstat_eq]; exact I.bound_active th' id hm
        task_active := fun tid id hm => by rw [hstat_eq]; exact I.task_active tid id hm
        cow_valid := fun id g' c' hc => by
          by_cases h1 : id = sid
          · subst h1; simp only [ssMaterializeCow, upd_same] at hc ⊢
            by_cases h2 : g' = g
            · subst h2; simp only [upd_same, Option.some.injEq] at hc; subst hc
              exact ⟨hsid_act, ⟨v, by simp [upd_other _ _ _ _ hgc, hglob]⟩, ⟨v, by simp [upd_same]⟩⟩
            · simp only [upd_other _ _ _ _ h2] at hc
              have ⟨ha, ⟨v0, hg'⟩, ⟨v1, hc'⟩⟩ := I.cow_valid id g' c' hc
              have hg'c : g' ≠ c := fun heq => by rw [heq, hfresh] at hg'; cases hg'
              have hc'c : c' ≠ c := fun heq => by rw [heq, hfresh] at hc'; cases hc'
              exact ⟨ha, ⟨v0, by simp [upd_other _ _ _ _ hg'c, hg']⟩, ⟨v1, by simp [upd_other _ _ _ _ hc'c, hc']⟩⟩
          · simp only [ssMaterializeCow, upd_other _ _ _ _ h1] at hc ⊢
            have ⟨ha, ⟨v0, hg'⟩, ⟨v1, hc'⟩⟩ := I.cow_valid id g' c' hc
            have hg'c : g' ≠ c := fun heq => by rw [heq, hfresh] at hg'; cases hg'
            have hc'c : c' ≠ c := fun heq => by rw [heq, hfresh] at hc'; cases hc'
            exact ⟨ha, ⟨v0, by simp [upd_other _ _ _ _ hg'c, hg']⟩, ⟨v1, by simp [upd_other _ _ _ _ hc'c, hc']⟩⟩
        cow_back := fun c' id g' v' hc => by
          by_cases h : c' = c
          · subst h; simp only [ssMaterializeCow, upd_same, CellKind.sessionCow.injEq] at hc
            obtain ⟨rfl, rfl, rfl⟩ := hc
            exact ⟨by simp [ssMaterializeCow, upd_same, hsid_act], by simp [ssMaterializeCow, upd_same]⟩
          · simp only [ssMaterializeCow, upd_other _ _ _ _ h] at hc
            have ⟨ha, hcw⟩ := I.cow_back c' id g' v' hc
            refine ⟨by rw [hstat_eq]; exact ha, ?_⟩
            by_cases hid : id = sid
            · subst hid
              have hne_g : g' ≠ g := fun heq => by rw [heq, hnone] at hcw; cases hcw
              simp [ssMaterializeCow, upd_same, upd_other _ _ _ _ hne_g, hcw]
            · simp [ssMaterializeCow, upd_other _ _ _ _ hid, hcw]
        dropped_clean := fun id g' hd => by
          rw [hstat_eq] at hd
          have hne : id ≠ sid := fun heq => by rw [heq, hsid_act] at hd; cases hd
          simp [ssMaterializeCow, upd_other _ _ _ _ hne, I.dropped_clean id g' hd] }
  | writeSessionCow th sid g c newVal hbound hglob hcow =>
    have ⟨hsid_act, _, ⟨v_old, hc_old⟩⟩ := I.cow_valid sid g c hcow
    refine
      { nextId_pos := I.nextId_pos, id_bounds := I.id_bounds, global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := I.bound_active, task_active := I.task_active
        cow_valid := fun id g' c' hc => by
          have ⟨ha, ⟨v0, hg'⟩, ⟨v1, hc'⟩⟩ := I.cow_valid id g' c' hc
          have hg'c : g' ≠ c := fun heq => by rw [heq, hc_old] at hg'; cases hg'
          refine ⟨ha, ⟨v0, by simp [ssWriteSessionCow, upd_other _ _ _ _ hg'c, hg']⟩, ?_⟩
          by_cases hcc : c' = c
          · subst hcc
            rw [hc_old] at hc'; cases hc'
            exact ⟨newVal, by simp [ssWriteSessionCow, upd_same]⟩
          · exact ⟨v1, by simp [ssWriteSessionCow, upd_other _ _ _ _ hcc, hc']⟩
        cow_back := fun c' id g' v' hc => by
          by_cases hcc : c' = c
          · subst hcc; simp only [ssWriteSessionCow, upd_same, CellKind.sessionCow.injEq] at hc
            obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨hsid_act, hcow⟩
          · simp only [ssWriteSessionCow, upd_other _ _ _ _ hcc] at hc; exact I.cow_back c' id g' v' hc
        dropped_clean := I.dropped_clean }
  | interrupt sid hact =>
    have hstat_eq : ∀ id, ((ssInterrupt sid s).sessions id).status = (s.sessions id).status := by
      intro id; by_cases h : id = sid <;> simp [ssInterrupt, h]
    have hcow_eq : ∀ id, ((ssInterrupt sid s).sessions id).cowOf = (s.sessions id).cowOf := by
      intro id; by_cases h : id = sid <;> simp [ssInterrupt, h]
    refine
      { nextId_pos := I.nextId_pos
        id_bounds := fun id hne => I.id_bounds id (by rwa [← hstat_eq id])
        global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th id hm => by rw [hstat_eq]; exact I.bound_active th id hm
        task_active := fun tid id hm => by rw [hstat_eq]; exact I.task_active tid id hm
        cow_valid := fun id g c hc => by rw [hcow_eq] at hc; rw [hstat_eq]; exact I.cow_valid id g c hc
        cow_back := fun c id g v hc => by rw [hstat_eq, hcow_eq]; exact I.cow_back c id g v hc
        dropped_clean := fun id g hd => by rw [hstat_eq] at hd; rw [hcow_eq]; exact I.dropped_clean id g hd }
  | endByExit th sid code hbound =>
    have hstat_eq : ∀ id, ((ssEndByExit sid code s).sessions id).status = (s.sessions id).status := by
      intro id; by_cases h : id = sid <;> simp [ssEndByExit, h]
    have hcow_eq : ∀ id, ((ssEndByExit sid code s).sessions id).cowOf = (s.sessions id).cowOf := by
      intro id; by_cases h : id = sid <;> simp [ssEndByExit, h]
    refine
      { nextId_pos := I.nextId_pos
        id_bounds := fun id hne => I.id_bounds id (by rwa [← hstat_eq id])
        global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th' id hm => by rw [hstat_eq]; exact I.bound_active th' id hm
        task_active := fun tid id hm => by rw [hstat_eq]; exact I.task_active tid id hm
        cow_valid := fun id g c hc => by rw [hcow_eq] at hc; rw [hstat_eq]; exact I.cow_valid id g c hc
        cow_back := fun c id g v hc => by rw [hstat_eq, hcow_eq]; exact I.cow_back c id g v hc
        dropped_clean := fun id g hd => by rw [hstat_eq] at hd; rw [hcow_eq]; exact I.dropped_clean id g hd }
  | taskCreated th sid tid hbound hfresh =>
    have hmem_sid : some sid ∈ (s.threads th).boundStack := by
      unfold ThreadRec.currentSession at hbound
      cases hst' : (s.threads th).boundStack with
      | nil => rw [hst'] at hbound; cases hbound
      | cons hd tl => rw [hst'] at hbound; subst hbound; exact List.mem_cons_self ..
    have hsid_act : (s.sessions sid).status = .active := I.bound_active th sid hmem_sid
    have hstat_eq : ∀ id, ((ssTaskCreated sid tid s).sessions id).status = (s.sessions id).status := by
      intro id; by_cases h : id = sid <;> simp [ssTaskCreated, h]
    have hcow_eq : ∀ id, ((ssTaskCreated sid tid s).sessions id).cowOf = (s.sessions id).cowOf := by
      intro id; by_cases h : id = sid <;> simp [ssTaskCreated, h]
    refine
      { nextId_pos := I.nextId_pos
        id_bounds := fun id hne => I.id_bounds id (by rwa [← hstat_eq id])
        global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th' id hm => by rw [hstat_eq]; exact I.bound_active th' id hm
        task_active := fun tid' id hm => by
          rw [hstat_eq]
          by_cases h : tid' = tid
          · subst h; simp only [ssTaskCreated, upd_same, Option.some.injEq] at hm; exact hm ▸ hsid_act
          · simp only [ssTaskCreated, upd_other _ _ _ _ h] at hm; exact I.task_active tid' id hm
        cow_valid := fun id g c hc => by rw [hcow_eq] at hc; rw [hstat_eq]; exact I.cow_valid id g c hc
        cow_back := fun c id g v hc => by rw [hstat_eq, hcow_eq]; exact I.cow_back c id g v hc
        dropped_clean := fun id g hd => by rw [hstat_eq] at hd; rw [hcow_eq]; exact I.dropped_clean id g hd }
  | taskFinished sid tid hmem =>
    have hstat_eq : ∀ id, ((ssTaskFinished sid tid s).sessions id).status = (s.sessions id).status := by
      intro id; by_cases h : id = sid <;> simp [ssTaskFinished, h]
    have hcow_eq : ∀ id, ((ssTaskFinished sid tid s).sessions id).cowOf = (s.sessions id).cowOf := by
      intro id; by_cases h : id = sid <;> simp [ssTaskFinished, h]
    refine
      { nextId_pos := I.nextId_pos
        id_bounds := fun id hne => I.id_bounds id (by rwa [← hstat_eq id])
        global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th' id hm => by rw [hstat_eq]; exact I.bound_active th' id hm
        task_active := fun tid' id hm => by
          rw [hstat_eq]
          by_cases h : tid' = tid
          · subst h; simp [ssTaskFinished, upd_same] at hm
          · simp only [ssTaskFinished, upd_other _ _ _ _ h] at hm; exact I.task_active tid' id hm
        cow_valid := fun id g c hc => by rw [hcow_eq] at hc; rw [hstat_eq]; exact I.cow_valid id g c hc
        cow_back := fun c id g v hc => by rw [hstat_eq, hcow_eq]; exact I.cow_back c id g v hc
        dropped_clean := fun id g hd => by rw [hstat_eq] at hd; rw [hcow_eq]; exact I.dropped_clean id g hd }
  | dropSession sid hact hno_th hno_t =>
    refine
      { nextId_pos := I.nextId_pos
        id_bounds := fun id hne => by
          by_cases h : id = sid
          · subst h; exact I.id_bounds id (by rw [hact]; decide)
          · simp only [ssDropSession, upd_other _ _ _ _ h] at hne; exact I.id_bounds id hne
        global_no_sess := I.global_no_sess
        track_exclusive := I.track_exclusive, track_unbound := I.track_unbound
        bound_active := fun th id hm => by
          have hne : id ≠ sid := fun heq => hno_th th (heq ▸ hm)
          simp [ssDropSession, upd_other _ _ _ _ hne, I.bound_active th id hm]
        task_active := fun tid id hm => by
          have hne : id ≠ sid := fun heq => hno_t tid (heq ▸ hm)
          simp [ssDropSession, upd_other _ _ _ _ hne, I.task_active tid id hm]
        cow_valid := fun id g c hc => by
          by_cases h : id = sid
          · subst h; simp [ssDropSession, upd_same] at hc
          · simp only [ssDropSession, upd_other _ _ _ _ h] at hc ⊢
            have ⟨ha, ⟨v0, hg⟩, ⟨v1, hc'⟩⟩ := I.cow_valid id g c hc
            exact ⟨ha, ⟨v0, by simp [hg]⟩, ⟨v1, by simp [hc', h]⟩⟩
        cow_back := fun c id g v hc => by
          unfold ssDropSession at hc; dsimp only at hc
          cases hcc : s.cells c with
          | sessionCow sid' g' v' =>
            simp only [hcc] at hc
            by_cases heq : sid' = sid
            · simp [heq] at hc
            · simp only [heq, ↓reduceIte, CellKind.sessionCow.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              have ⟨ha, hcw⟩ := I.cow_back c sid' g' v' hcc
              simp [ssDropSession, upd_other _ _ _ _ heq, ha, hcw]
          | _ => simp [hcc] at hc
        dropped_clean := fun id g hd => by
          by_cases h : id = sid
          · subst h; simp [ssDropSession, upd_same]
          · simp only [ssDropSession, upd_other _ _ _ _ h] at hd ⊢; exact I.dropped_clean id g hd }

theorem sessInv_reachable {s : SessState} (hr : SessReach s) : SessInv s := by
  induction hr with
  | init => exact sessInv_init
  | step _ hst ih => exact sessInv_step ih hst

/-- **Theorem 4.1 (`session_global_cell_immutability`, spec 044 FR2 & FR3):**
    Once a cell `g` is frozen as `.globalFrozen v0`, NO subsequent transition of `session.rs`
    (session creation, COW materialization, session writes, session drops, or deferred pristine
    tracking) EVER mutates or frees `g`! -/
theorem session_global_cell_immutability {s s' : SessState} (I : SessInv s)
    (hst : SessStep s s') {g : CellId} {v0 : Val} (hg : s.cells g = .globalFrozen v0) :
    s'.cells g = .globalFrozen v0 := by
  cases hst with
  | mkPristineCell _ c _ _ hun =>
    have hne : g ≠ c := fun h => by rw [h, hun] at hg; cases hg
    simp [ssMkPristineCell, upd_other _ _ _ _ hne, hg]
  | freeze => simp [ssFreeze, hg]
  | enterPristineTrack _ _ _ => exact hg
  | exitPristineTrack _ _ _ => exact hg
  | newSession _ => exact hg
  | bindPush _ _ _ _ => exact hg
  | bindPop _ _ => exact hg
  | materializeCow _ _ _ c _ _ _ _ hfresh =>
    have hne : g ≠ c := fun h => by rw [h, hfresh] at hg; cases hg
    simp [ssMaterializeCow, upd_other _ _ _ _ hne, hg]
  | writeSessionCow _ sid g' c _ _ _ hcow =>
    have ⟨_, _, ⟨_, hc_cow⟩⟩ := I.cow_valid sid g' c hcow
    have hne : g ≠ c := fun h => by rw [h, hc_cow] at hg; cases hg
    simp [ssWriteSessionCow, upd_other _ _ _ _ hne, hg]
  | interrupt _ _ => exact hg
  | endByExit _ _ _ _ => exact hg
  | taskCreated _ _ _ _ _ => exact hg
  | taskFinished _ _ _ => exact hg
  | dropSession _ _ _ _ => simp [ssDropSession, hg]

/-- **Theorem 4.2 (`session_cross_isolation_and_no_uaf`, spec 044 FR1, FR3, DEC-8, OQ2):**
    In every reachable state of `session.rs`:
    1. **Cross-session COW disjointness:** distinct sessions `sid1 ≠ sid2` NEVER share a private
       COW cell (`cowOf g` values are strictly disjoint across sessions);
    2. **Zero UAF on active sessions & tasks:** every session bound to any thread OR attached to
       any unfinished task is `.active`, and every materialized COW cell it accesses is live;
    3. **Thread-scoped deferred pristine tracking (DEC-8):** when `globalTracking = false`,
       NO thread bound to a live session (`currentSession = some sid`) EVER observes
       `sessTracking = true`, so a live session's local cells can NEVER leak into `PRISTINE`;
    4. **Clean teardown on `Session::drop` (OQ2):** a dropped session retains ZERO COW cells
       and ZERO live `sessionCow` heap cells. -/
theorem session_cross_isolation_and_no_uaf {s : SessState} (hr : SessReach s) :
    (∀ sid1 sid2 g1 g2 c,
      (s.sessions sid1).cowOf g1 = some c → (s.sessions sid2).cowOf g2 = some c →
      sid1 = sid2 ∧ g1 = g2) ∧
    (∀ th sid, some sid ∈ (s.threads th).boundStack → (s.sessions sid).status = .active) ∧
    (∀ tid sid, s.taskSession tid = some sid → (s.sessions sid).status = .active) ∧
    (∀ th sid, s.globalTracking = false → (s.threads th).currentSession = some sid →
      sessTracking s th = false) ∧
    (∀ sid c g v, (s.sessions sid).status = .dropped → s.cells c ≠ .sessionCow sid g v) := by
  have I := sessInv_reachable hr
  refine ⟨?_, I.bound_active, I.task_active, ?_, ?_⟩
  · intro sid1 sid2 g1 g2 c h1 h2
    have ⟨_, _, ⟨v1, hc1⟩⟩ := I.cow_valid sid1 g1 c h1
    have ⟨_, _, ⟨v2, hc2⟩⟩ := I.cow_valid sid2 g2 c h2
    rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
  · intro th sid hglob hcur
    unfold sessTracking; rw [hglob, Bool.false_or]
    cases htr : (s.threads th).threadTracking with
    | false => simp
    | true =>
      have hlock := (I.track_exclusive th).mp htr
      have hunb := I.track_unbound th hlock
      rw [hcur] at hunb; cases hunb
  · intro sid c g v hdrop hcow
    have ⟨ha, _⟩ := I.cow_back c sid g v hcow
    rw [hdrop] at ha; cases ha

/-- **Theorem 4.3 (`bound_raii_roundtrip`):** Pushing a `Bound` guard (`ssBindPush`) and
    dropping it (`ssBindPop`) restores the exact prior thread state (including `currentSession`). -/
theorem bound_raii_roundtrip (th : ThreadId) (msid : Option SessionId) (s : SessState) :
    ((ssBindPop th (ssBindPush th msid s)).threads th) = s.threads th := by
  simp [ssBindPop, ssBindPush, upd_same]

-- ============================================================================
-- PART 5: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms rc_zone_semantics
#print axioms st_inc_overflow_lands_in_stuck_st
#print axioms mark_mt_encoding_exact
#print axioms mark_mt_one_is_minus_one
#print axioms sticky_trapdoor_dec_margin
#print axioms sticky_trapdoor_inc_margin
#print axioms bug_r1_array_push_mt_unique_data_race
#print axioms fixed_mt_unique_acquire_fence_hb
#print axioms exclusive_means_sole_handle
#print axioms graphInv_step
#print axioms graphInv_reachable
#print axioms shared_begins_with_minus_one
#print axioms shared_at_once
#print axioms hybrid_rc_no_dangling_or_uaf
#print axioms hybrid_rc_st_thread_locality_and_mt_closedness
#print axioms sessInv_reachable
#print axioms session_global_cell_immutability
#print axioms session_cross_isolation_and_no_uaf
#print axioms bound_raii_roundtrip

end SessionRefcount

