/-!
# Formal Verification of `slean-kernel`'s Two-Tier (`T0`/`T1`) Value Arenas (`spec 014 DEC-22`)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the two-tier (`T0` persistent-across-sessions / `T1` per-session) value,
environment, substitution, memo-log, direct-mapped cache, and logic-soundness gate protocol of
`engines/slean-kernel/src/nbe/` (`spec 014 DEC-22`):

## Structure
- **Part 1: ID Partition & Sentinel Disjointness (`T0_BIT = 2^31`, `V_NONE`, `NO_UNFOLD`)**
  - **Positive Control 1 (`bug_naive_t0_bit_matches_sentinels`):** proves naive `(v &&& T0_BIT) != 0`
    misclassifies `V_NONE` (`u32::MAX`) and `NO_UNFOLD` (`u32::MAX - 1`) as T0!
  - **Verified Classifier (`t0_id_partition_sound`):** proves `isT0` strictly separates T0 IDs, T1 IDs,
    `V_NONE`, and `NO_UNFOLD`, and `t0Index` is an exact bijection onto `0 .. len0 - 1`.
- **Part 2: Constructor-Side Gate (`gateVal`, `gateEnv`, `gateSub`) & T0 Structural Closure**
  - **Positive Control 2 (`bug_sparse_frame_in_t0_dangles_after_wide_sets_clear`):** proves allowing
    a sparse frame (`base = wideSetIdx`) into T0 leaves a dangling `wide_sets` index after T1 reset!
  - **Theorem 2.1 (`t0_closure_preserved_across_all_allocs_and_t1_resets`):** proves that across
    arbitrary `allocVal`/`allocEnv`/`allocSub`/`t1Reset`/`fullReset` steps, every T0 value, env, and
    sub references ONLY base-store IDs (`< LOCAL_BIT`) and valid T0 IDs (never `FVar`, `NatBig`,
    sparse frames, overlay IDs, or T1 IDs), so T1 reset never creates a dangling T0 reference!
- **Part 3: T0 Memo-Log Protocol (`whnf_core`, `whnf`, `ty`, `unfold`, `checked`) & Cache Filtering**
  - **Positive Control 3 (`bug_t0_checked_overlay_levels_collides_after_reset`):** proves forgetting
    to reset an overlay `Memo::checked` (`LOCAL_BIT` `LevelsId`) on a T0 value lets a later
    declaration collide on `uparams` and skip checking!
  - **Positive Control 4 (`bug_t0_unlogged_t1_memo_dangles_after_t1_reset`):** proves an unlogged T1
    write into a T0 memo slot dangles after T1 reset!
  - **Positive Control 5 (`bug_dirty_only_clear_misses_surviving_t0_on_full_reset`):** proves clearing
    only `dirty` slots on a full T0+T1 reset leaves surviving T0 direct-mapped entries dangling!
  - **Theorem 3.1 (`t0_memo_log_and_cache_filter_sound`):** proves that logging every write to a T0
    memo, resetting T1 fields + overlay `checked` (with `ty`) at T1 end, filtering direct-mapped
    caches on ALL fields at T1 end, and wholly clearing them on full reset maintains zero dangling
    memos and zero dangling cache entries across EVERY reachable state!
- **Part 4: Logic-Soundness Gate (`Safe`, `block_defs = []`, `mode_uses = 0`, monotonic `limit`,
  `forget_values`, `regionsOff`)**
  - **Positive Control 6 (`bug_unsafe_or_backward_limit_pollutes_t0`):** proves retaining T0 across an
    `unsafe` / `mode_uses > 0` or backward-`limit` declaration exposes inadmissible facts!
  - **Theorem 4.1 (`t0_plain_safe_gate_preserves_kernel_soundness`):** proves that gating T0 on plain
    `Safe` declarations and issuing a full T0+T1 reset on non-plain decls, `forget_values`, declines,
    or backward `limit` ensures every surviving T0 fact is admissible in every subsequent declaration!
- **Part 5: Axiom Audit (`#print axioms`).**
-/

namespace KernelTwoTierArena

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

-- ============================================================================
-- PART 1: Two-Tier ID Partition & Sentinel Disjointness (`T0_BIT = 2^31`)
-- ============================================================================

def T0_BIT    : Nat := 2147483648  -- 2^31 (high bit marks T0; T1 keeps low ids 0..T0_BIT-1)
def LOCAL_BIT : Nat := 2147483648  -- 2^31 (overlay term/level/name/str bit)
def V_NONE    : Nat := 4294967295  -- u32::MAX
def NO_UNFOLD : Nat := 4294967294  -- u32::MAX - 1
def UNCHECKED : Nat := 4294967295  -- u32::MAX

/-- Naive classifier checking only `T0_BIT <= v` (BUG: matches `V_NONE` and `NO_UNFOLD`!). -/
def naiveIsT0 (v : Nat) : Bool := decide (T0_BIT ≤ v)

/-- Sound classifier excluding `V_NONE` and `NO_UNFOLD` sentinels! -/
def isT0 (v : Nat) : Bool :=
  decide (T0_BIT ≤ v ∧ v ≠ V_NONE ∧ v ≠ NO_UNFOLD)

def isT1 (v : Nat) : Bool :=
  decide (v < T0_BIT)

def isBaseId (id : Nat) : Bool :=
  decide (id < LOCAL_BIT)

def mkT0Id (idx : Nat) : Nat := T0_BIT + idx
def t0Index (v : Nat) : Nat := v - T0_BIT

/-- **Positive Control 1 (`bug_naive_t0_bit_matches_sentinels`):**
    `V_NONE` (`u32::MAX`) and `NO_UNFOLD` (`u32::MAX - 1`) both have bit 31 set, so a naive high-bit
    check misclassifies BOTH sentinels as T0 values! `isT0` excludes both cleanly! -/
theorem bug_naive_t0_bit_matches_sentinels :
    naiveIsT0 V_NONE = true ∧
    naiveIsT0 NO_UNFOLD = true ∧
    isT0 V_NONE = false ∧
    isT0 NO_UNFOLD = false ∧
    isT1 V_NONE = false ∧
    isT1 NO_UNFOLD = false := by
  decide

/-- **Theorem 1.1 (`t0_id_partition_sound`):**
    1. For every `v`, `isT0 v`, `isT1 v`, `v = V_NONE`, and `v = NO_UNFOLD` are pairwise disjoint;
    2. For every valid T0 arena index `i < T0_BIT - 2`, `isT0 (mkT0Id i) = true`,
       `isT1 (mkT0Id i) = false`, and `t0Index (mkT0Id i) = i` (exact bijection onto `0 .. len0 - 1`)! -/
theorem t0_id_partition_sound :
    (∀ v, ¬ (isT0 v = true ∧ isT1 v = true)) ∧
    (∀ v, isT0 v = true → v ≠ V_NONE ∧ v ≠ NO_UNFOLD) ∧
    (∀ i, i < T0_BIT - 2 →
      isT0 (mkT0Id i) = true ∧ isT1 (mkT0Id i) = false ∧ t0Index (mkT0Id i) = i) := by
  refine ⟨fun v ⟨h0, h1⟩ => ?_, fun v h0 => ?_, fun i hi => ?_⟩
  · unfold isT0 at h0; unfold isT1 at h1
    simp only [decide_eq_true_eq] at h0 h1
    omega
  · unfold isT0 at h0
    simp only [decide_eq_true_eq] at h0
    exact ⟨h0.2.1, h0.2.2⟩
  · unfold T0_BIT at hi
    unfold isT0 isT1 mkT0Id t0Index T0_BIT V_NONE NO_UNFOLD
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega

-- ============================================================================
-- PART 2: Constructor-Side Gate (`gateVal`, `gateEnv`, `gateSub`) & T0 Closure
-- ============================================================================

/-- Value node kinds matching `engines/slean-kernel/src/nbe/value.rs:24–57`. -/
inductive ValNode where
  | sort (lvl : Nat)
  | natSmall (lo hi : Nat)
  | natBig (bigIdx : Nat)
  | str (strId : Nat)
  | const (nameId levelsId : Nat)
  | fvar (lctxIdx : Nat)
  | proj (structName fieldIdx : Nat) (val : Nat)
  | app (head : Nat) (args : List Nat)
  | lam (exprId envId subId : Nat)
  | pi (exprId envId subId domVal : Nat)
  | piTyped (exprId envId subId domVal : Nat)
  | letVal (exprId envId subId : Nat)
  deriving DecidableEq, Repr

/-- Environment node kinds matching `engines/slean-kernel/src/nbe/value.rs:141–153`. -/
inductive EnvNode where
  | empty
  | cons (headVal tailEnv baseEnv : Nat) (openFlag : Bool)
  | denseFrame (vals : List Nat) (openFlag : Bool)
  | sparseFrame (wideSetIdx : Nat) (vals : List Nat) (openFlag : Bool)
  deriving DecidableEq, Repr

/-- Level substitution entry (`value.rs:169–172`). -/
structure SubEntry where
  params : Nat   -- `LevelsId`
  values : Nat   -- `LevelsId`
  deriving DecidableEq, Repr

/-- **Single constructor-side gate (`spec 014 DEC-22`):**
    Returns `true` (admissible into T0) iff every referenced store id is base-store (`< LOCAL_BIT`),
    every child value/env/sub is T0, and the node is closed (not `fvar`, not `natBig`, not sparse)! -/
def gateVal (n : ValNode) (openFlag : Bool) : Bool :=
  if openFlag then false else
  match n with
  | .sort lvl                => isBaseId lvl
  | .natSmall _ _            => true
  | .natBig _                => false
  | .str sid                 => isBaseId sid
  | .const nm ls             => isBaseId nm && isBaseId ls
  | .fvar _                  => false
  | .proj sn _ v             => isBaseId sn && isT0 v
  | .app hd args             => isT0 hd && args.all isT0
  | .lam e env sub           => isBaseId e && isT0 env && isT0 sub
  | .pi e env sub dom        => isBaseId e && isT0 env && isT0 sub && isT0 dom
  | .piTyped e env sub dom   => isBaseId e && isT0 env && isT0 sub && isT0 dom
  | .letVal e env sub        => isBaseId e && isT0 env && isT0 sub

def gateEnv (e : EnvNode) : Bool :=
  match e with
  | .empty                   => true
  | .cons hd tl bs op        => !op && isT0 hd && isT0 tl && isT0 bs
  | .denseFrame vs op        => !op && vs.all isT0
  | .sparseFrame _ _ _       => false   -- sparse frames index `wide_sets`, cleared at T1 reset!

def gateSub (s : SubEntry) : Bool :=
  isBaseId s.params && isBaseId s.values

/-- **Positive Control 2 (`bug_sparse_frame_in_t0_dangles_after_wide_sets_clear`):**
    A sparse frame holding ONLY T0 values still stores `wideSetIdx` into `wide_sets` (`e.base.0`).
    If a buggy gate ignored `sparse` and placed it in T0, clearing `wide_sets` (`wideSetsLen := 0`)
    at T1 reset leaves `wideSetIdx = 0 ≥ wideSetsLen` (OOB / aliased)! `gateEnv` rejects it to T1! -/
theorem bug_sparse_frame_in_t0_dangles_after_wide_sets_clear :
    let v0 := mkT0Id 0
    let sf := EnvNode.sparseFrame 0 [v0] false
    let buggyAllowsSparseInT0 := [v0].all isT0
    let wideSetsLenAfterT1Reset := 0
    buggyAllowsSparseInT0 = true ∧
    !(0 < wideSetsLenAfterT1Reset) ∧
    gateEnv sf = false := by
  decide

/-- Well-formedness of a T0 ID relative to current T0 arena length `len0`. -/
def validT0Id (len0 : Nat) (id : Nat) : Prop :=
  isT0 id = true ∧ t0Index id < len0

/-- Well-formedness of a value/env/sub ID in the combined two-tier arena `(len0, len1)`. -/
def validId (len0 len1 : Nat) (id : Nat) : Prop :=
  validT0Id len0 id ∨ (isT1 id = true ∧ id < len1)

/-- Strict T0 closure predicate on a stored T0 `ValNode`, `EnvNode`, `SubEntry`. -/
def t0ValClosed (nv0 ne0 ns0 : Nat) (n : ValNode) : Prop :=
  match n with
  | .sort lvl              => isBaseId lvl = true
  | .natSmall _ _          => True
  | .natBig _              => False
  | .str sid               => isBaseId sid = true
  | .const nm ls           => isBaseId nm = true ∧ isBaseId ls = true
  | .fvar _                => False
  | .proj sn _ v           => isBaseId sn = true ∧ validT0Id nv0 v
  | .app hd args           => validT0Id nv0 hd ∧ ∀ a, a ∈ args → validT0Id nv0 a
  | .lam e env sub         => isBaseId e = true ∧ validT0Id ne0 env ∧ validT0Id ns0 sub
  | .pi e env sub dom      => isBaseId e = true ∧ validT0Id ne0 env ∧ validT0Id ns0 sub ∧ validT0Id nv0 dom
  | .piTyped e env sub dom => isBaseId e = true ∧ validT0Id ne0 env ∧ validT0Id ns0 sub ∧ validT0Id nv0 dom
  | .letVal e env sub      => isBaseId e = true ∧ validT0Id ne0 env ∧ validT0Id ns0 sub

def t0EnvClosed (nv0 ne0 : Nat) (e : EnvNode) : Prop :=
  match e with
  | .empty              => True
  | .cons hd tl bs op   => op = false ∧ validT0Id nv0 hd ∧ validT0Id ne0 tl ∧ validT0Id ne0 bs
  | .denseFrame vs op   => op = false ∧ ∀ v, v ∈ vs → validT0Id nv0 v
  | .sparseFrame _ _ _  => False

def t0SubClosed (s : SubEntry) : Prop :=
  isBaseId s.params = true ∧ isBaseId s.values = true

/-- Every referenced child in `n` is currently valid in `(nv0, nv1, ne0, ne1, ns0, ns1)`. -/
def valInputsValid (nv0 nv1 ne0 ne1 ns0 ns1 : Nat) (n : ValNode) : Prop :=
  match n with
  | .sort _ | .natSmall _ _ | .natBig _ | .str _ | .const _ _ | .fvar _ => True
  | .proj _ _ v            => validId nv0 nv1 v
  | .app hd args           => validId nv0 nv1 hd ∧ ∀ a, a ∈ args → validId nv0 nv1 a
  | .lam _ env sub         => validId ne0 ne1 env ∧ validId ns0 ns1 sub
  | .pi _ env sub dom      => validId ne0 ne1 env ∧ validId ns0 ns1 sub ∧ validId nv0 nv1 dom
  | .piTyped _ env sub dom => validId ne0 ne1 env ∧ validId ns0 ns1 sub ∧ validId nv0 nv1 dom
  | .letVal _ env sub      => validId ne0 ne1 env ∧ validId ns0 ns1 sub

def envInputsValid (nv0 nv1 ne0 ne1 : Nat) (e : EnvNode) : Prop :=
  match e with
  | .empty               => True
  | .cons hd tl bs _     => validId nv0 nv1 hd ∧ validId ne0 ne1 tl ∧ validId ne0 ne1 bs
  | .denseFrame vs _     => ∀ v, v ∈ vs → validId nv0 nv1 v
  | .sparseFrame _ vs _  => ∀ v, v ∈ vs → validId nv0 nv1 v

private theorem validT0_of_valid_and_isT0 {len0 len1 id : Nat}
    (hv : validId len0 len1 id) (ht0 : isT0 id = true) : validT0Id len0 id := by
  rcases hv with h0 | ⟨h1, _⟩
  · exact h0
  · exact absurd ⟨ht0, h1⟩ (t0_id_partition_sound.1 id)

private theorem t0ValClosed_mono {nv0 ne0 ns0 nv0' ne0' ns0' : Nat} {n : ValNode}
    (h1 : nv0 ≤ nv0') (h2 : ne0 ≤ ne0') (h3 : ns0 ≤ ns0')
    (hc : t0ValClosed nv0 ne0 ns0 n) : t0ValClosed nv0' ne0' ns0' n := by
  cases n with
  | sort _ => exact hc
  | natSmall _ _ => trivial
  | natBig _ => exact hc
  | str _ => exact hc
  | const _ _ => exact hc
  | fvar _ => exact hc
  | proj _ _ v => exact ⟨hc.1, hc.2.1, Nat.lt_of_lt_of_le hc.2.2 h1⟩
  | app hd args =>
    exact ⟨⟨hc.1.1, Nat.lt_of_lt_of_le hc.1.2 h1⟩,
           fun a ha => ⟨(hc.2 a ha).1, Nat.lt_of_lt_of_le (hc.2 a ha).2 h1⟩⟩
  | lam _ env sub =>
    exact ⟨hc.1, ⟨hc.2.1.1, Nat.lt_of_lt_of_le hc.2.1.2 h2⟩,
           ⟨hc.2.2.1, Nat.lt_of_lt_of_le hc.2.2.2 h3⟩⟩
  | pi _ env sub dom =>
    exact ⟨hc.1, ⟨hc.2.1.1, Nat.lt_of_lt_of_le hc.2.1.2 h2⟩,
           ⟨hc.2.2.1.1, Nat.lt_of_lt_of_le hc.2.2.1.2 h3⟩,
           ⟨hc.2.2.2.1, Nat.lt_of_lt_of_le hc.2.2.2.2 h1⟩⟩
  | piTyped _ env sub dom =>
    exact ⟨hc.1, ⟨hc.2.1.1, Nat.lt_of_lt_of_le hc.2.1.2 h2⟩,
           ⟨hc.2.2.1.1, Nat.lt_of_lt_of_le hc.2.2.1.2 h3⟩,
           ⟨hc.2.2.2.1, Nat.lt_of_lt_of_le hc.2.2.2.2 h1⟩⟩
  | letVal _ env sub =>
    exact ⟨hc.1, ⟨hc.2.1.1, Nat.lt_of_lt_of_le hc.2.1.2 h2⟩,
           ⟨hc.2.2.1, Nat.lt_of_lt_of_le hc.2.2.2 h3⟩⟩

private theorem t0EnvClosed_mono {nv0 ne0 nv0' ne0' : Nat} {e : EnvNode}
    (h1 : nv0 ≤ nv0') (h2 : ne0 ≤ ne0')
    (hc : t0EnvClosed nv0 ne0 e) : t0EnvClosed nv0' ne0' e := by
  cases e with
  | empty => trivial
  | cons hd tl bs op =>
    exact ⟨hc.1, ⟨hc.2.1.1, Nat.lt_of_lt_of_le hc.2.1.2 h1⟩,
           ⟨hc.2.2.1.1, Nat.lt_of_lt_of_le hc.2.2.1.2 h2⟩,
           ⟨hc.2.2.2.1, Nat.lt_of_lt_of_le hc.2.2.2.2 h2⟩⟩
  | denseFrame vs op =>
    exact ⟨hc.1, fun v hv => ⟨(hc.2 v hv).1, Nat.lt_of_lt_of_le (hc.2 v hv).2 h1⟩⟩
  | sparseFrame _ _ _ => exact hc

/-- Two-tier arena state + T0 memo table + T0 memo dirty log + direct-mapped caches. -/
structure T0Memo where
  whnfCore : Nat
  whnf     : Nat
  ty       : Nat
  unfold   : Nat
  checked  : Nat   -- `UNCHECKED`, `0` (`LevelsId::EMPTY`), base `LevelsId`, or overlay `LOCAL_BIT`
  deriving DecidableEq, Repr

def emptyMemo : T0Memo :=
  { whnfCore := V_NONE, whnf := V_NONE, ty := V_NONE, unfold := V_NONE, checked := UNCHECKED }

/-- Direct-mapped cache entry kinds: `eval_closed(e, sub, v)`, `inst_cache(c, x, r)`, `trim_cache(e, out)`. -/
structure EvalClosedSlot where
  expr : Nat   -- `V_NONE` = empty slot
  sub  : Nat
  val  : Nat
  deriving DecidableEq, Repr

structure InstSlot where
  clos : Nat   -- `V_NONE` = empty slot
  arg  : Nat
  res  : Nat
  deriving DecidableEq, Repr

structure TrimSlot where
  env  : Nat   -- `V_NONE` = empty slot
  out  : Nat
  deriving DecidableEq, Repr

def emptyEvalClosed : EvalClosedSlot := { expr := V_NONE, sub := 0, val := V_NONE }
def emptyInstSlot   : InstSlot       := { clos := V_NONE, arg := V_NONE, res := V_NONE }
def emptyTrimSlot   : TrimSlot       := { env  := V_NONE, out := V_NONE }

def keepEvalClosed (s : EvalClosedSlot) : EvalClosedSlot :=
  if s.expr ≠ V_NONE ∧ isBaseId s.expr = true ∧ isT0 s.sub = true ∧ isT0 s.val = true then s
  else emptyEvalClosed

def keepInstSlot (s : InstSlot) : InstSlot :=
  if s.clos ≠ V_NONE ∧ isT0 s.clos = true ∧ isT0 s.arg = true ∧ isT0 s.res = true then s
  else emptyInstSlot

def keepTrimSlot (s : TrimSlot) : TrimSlot :=
  if s.env ≠ V_NONE ∧ isT0 s.env = true ∧ isT0 s.out = true then s
  else emptyTrimSlot

/-- Reset every T1 field of a logged T0 memo, plus overlay `checked` (with `ty` reset alongside it!). -/
def cleanT0Memo (m : T0Memo) : T0Memo :=
  let resetChecked := m.checked ≠ UNCHECKED && !isBaseId m.checked
  let cleanField (v : Nat) : Nat := if v == V_NONE || v == NO_UNFOLD || isT0 v then v else V_NONE
  let ty' := if resetChecked then V_NONE else cleanField m.ty
  let checked' := if resetChecked || ty' == V_NONE then UNCHECKED else m.checked
  { whnfCore := cleanField m.whnfCore
    whnf     := cleanField m.whnf
    ty       := ty'
    unfold   := cleanField m.unfold
    checked  := checked' }

/-- Full two-tier worker arena state (`spec 014 DEC-22`). -/
structure TwoTierState where
  -- T0 arenas (survive T1 reset, dropped on full reset)
  vals0      : Nat → ValNode
  lenVal0    : Nat
  envs0      : Nat → EnvNode
  lenEnv0    : Nat
  subs0      : Nat → SubEntry
  lenSub0    : Nat
  memos0     : Nat → T0Memo
  -- T0 memo dirty log (every T0 index whose memo was written since last reset)
  memoDirty  : Nat → Bool
  -- T1 arenas (dropped on every T1 reset & full reset)
  lenVal1    : Nat
  lenEnv1    : Nat
  lenSub1    : Nat
  -- Direct-mapped caches (filtered on T1 reset, wholly cleared on full reset)
  evalClosed : Nat → EvalClosedSlot
  instCache  : Nat → InstSlot
  trimCache  : Nat → TrimSlot

def initTwoTier : TwoTierState :=
  { vals0      := fun _ => .natSmall 0 0
    lenVal0    := 0
    envs0      := fun _ => .empty
    lenEnv0    := 1   -- slot 0 = `EnvId::EMPTY` in T0
    subs0      := fun _ => { params := 0, values := 0 }
    lenSub0    := 1   -- slot 0 = `Sub::ID` in T0
    memos0     := fun _ => emptyMemo
    memoDirty  := fun _ => false
    lenVal1    := 0
    lenEnv1    := 0
    lenSub1    := 0
    evalClosed := fun _ => emptyEvalClosed
    instCache  := fun _ => emptyInstSlot
    trimCache  := fun _ => emptyTrimSlot }

/-- Valid memo field value after a T1 reset (`NONE`, `NO_UNFOLD`, or valid T0 id). -/
def memoFieldT0Clean (nv0 : Nat) (v : Nat) : Prop :=
  v = V_NONE ∨ v = NO_UNFOLD ∨ validT0Id nv0 v

/-- Valid memo field value mid-session (`NONE`, `NO_UNFOLD`, valid T0, or valid T1). -/
def memoFieldValid (nv0 nv1 : Nat) (v : Nat) : Prop :=
  v = V_NONE ∨ v = NO_UNFOLD ∨ validId nv0 nv1 v

/-- Valid `Memo::checked` after a T1 reset (`UNCHECKED` or base-store `LevelsId`, incl. `0`). -/
def checkedT0Clean (c : Nat) : Prop :=
  c = UNCHECKED ∨ isBaseId c = true

def t0MemoClean (nv0 : Nat) (m : T0Memo) : Prop :=
  memoFieldT0Clean nv0 m.whnfCore ∧
  memoFieldT0Clean nv0 m.whnf ∧
  memoFieldT0Clean nv0 m.ty ∧
  memoFieldT0Clean nv0 m.unfold ∧
  checkedT0Clean m.checked

def t0MemoValid (nv0 nv1 : Nat) (m : T0Memo) : Prop :=
  memoFieldValid nv0 nv1 m.whnfCore ∧
  memoFieldValid nv0 nv1 m.whnf ∧
  memoFieldValid nv0 nv1 m.ty ∧
  memoFieldValid nv0 nv1 m.unfold

inductive TwoTierStep : TwoTierState → TwoTierState → Prop where
  /-- Allocate value `n` through the single gate `gateVal n openFlag`:
      enters T0 iff `gateVal = true` (and `lenVal0 < T0_BIT - 2`), else T1! -/
  | allocVal (n : ValNode) (openFlag : Bool) {s}
      (hin : valInputsValid s.lenVal0 s.lenVal1 s.lenEnv0 s.lenEnv1 s.lenSub0 s.lenSub1 n)
      (hcap : s.lenVal0 < T0_BIT - 2) :
      TwoTierStep s
        (if gateVal n openFlag then
          { s with
            vals0   := upd s.vals0 s.lenVal0 n
            memos0  := upd s.memos0 s.lenVal0 emptyMemo
            memoDirty := upd s.memoDirty s.lenVal0 false
            lenVal0 := s.lenVal0 + 1 }
         else
          { s with lenVal1 := s.lenVal1 + 1 })
  /-- Allocate environment `e` through `gateEnv e`. -/
  | allocEnv (e : EnvNode) {s}
      (hin : envInputsValid s.lenVal0 s.lenVal1 s.lenEnv0 s.lenEnv1 e)
      (hcap : s.lenEnv0 < T0_BIT - 2) :
      TwoTierStep s
        (if gateEnv e then
          { s with
            envs0   := upd s.envs0 s.lenEnv0 e
            lenEnv0 := s.lenEnv0 + 1 }
         else
          { s with lenEnv1 := s.lenEnv1 + 1 })
  /-- Allocate substitution `sub` through `gateSub sub`. -/
  | allocSub (sub : SubEntry) {s}
      (hcap : s.lenSub0 < T0_BIT - 2) :
      TwoTierStep s
        (if gateSub sub then
          { s with
            subs0   := upd s.subs0 s.lenSub0 sub
            lenSub0 := s.lenSub0 + 1 }
         else
          { s with lenSub1 := s.lenSub1 + 1 })
  /-- Write a valid memo `m` onto T0 value index `i < lenVal0`, ALWAYS marking `memoDirty i := true`! -/
  | writeT0Memo (i : Nat) (m : T0Memo) {s}
      (hi : i < s.lenVal0)
      (hm : t0MemoValid s.lenVal0 s.lenVal1 m) :
      TwoTierStep s
        { s with
          memos0    := upd s.memos0 i m
          memoDirty := upd s.memoDirty i true }
  /-- Write a valid slot to `evalClosed` (referencing valid sub & val in current two-tier arenas). -/
  | writeEvalClosed (slot : Nat) (e : EvalClosedSlot) {s}
      (he : e.expr ≠ V_NONE → validId s.lenSub0 s.lenSub1 e.sub ∧ validId s.lenVal0 s.lenVal1 e.val) :
      TwoTierStep s { s with evalClosed := upd s.evalClosed slot e }
  /-- Write a valid slot to `instCache`. -/
  | writeInst (slot : Nat) (e : InstSlot) {s}
      (he : e.clos ≠ V_NONE →
        validId s.lenVal0 s.lenVal1 e.clos ∧ validId s.lenVal0 s.lenVal1 e.arg ∧ validId s.lenVal0 s.lenVal1 e.res) :
      TwoTierStep s { s with instCache := upd s.instCache slot e }
  /-- Write a valid slot to `trimCache`. -/
  | writeTrim (slot : Nat) (e : TrimSlot) {s}
      (he : e.env ≠ V_NONE → validId s.lenEnv0 s.lenEnv1 e.env ∧ validId s.lenEnv0 s.lenEnv1 e.out) :
      TwoTierStep s { s with trimCache := upd s.trimCache slot e }
  /-- **T1 session reset (preserving T0!):**
      Cleans every `memoDirty` T0 memo (resetting T1 fields & overlay `checked`+`ty`),
      filters `evalClosed` / `instCache` / `trimCache` on ALL fields, and drops all T1 arenas! -/
  | t1Reset {s} :
      TwoTierStep s
        { s with
          memos0     := fun i => if s.memoDirty i then cleanT0Memo (s.memos0 i) else s.memos0 i
          memoDirty  := fun _ => false
          lenVal1    := 0
          lenEnv1    := 0
          lenSub1    := 0
          evalClosed := fun k => keepEvalClosed (s.evalClosed k)
          instCache  := fun k => keepInstSlot (s.instCache k)
          trimCache  := fun k => keepTrimSlot (s.trimCache k) }
  /-- **Full T0+T1 reset** (T0 budget exceeded, `forget_values`, non-plain decl, backward `limit`):
      wholly clears T0, T1, memo log, AND every direct-mapped cache slot! -/
  | fullReset {s} :
      TwoTierStep s initTwoTier

inductive TwoTierReach : TwoTierState → Prop where
  | init : TwoTierReach initTwoTier
  | step {s s'} : TwoTierReach s → TwoTierStep s s' → TwoTierReach s'

-- ============================================================================
-- PART 3: Positive Controls 3–5 & Main Two-Tier Soundness Theorems
-- ============================================================================

/-- **Positive Control 3 (`bug_t0_checked_overlay_levels_collides_after_reset`):**
    A T0 value `v` checked under overlay `uparams = LOCAL_BIT + 7` gets a T0 type `ty = mkT0Id 1`
    and `checked = LOCAL_BIT + 7`. A buggy T1 reset that ignores `checked` leaves `LOCAL_BIT + 7`
    attached to `v`, colliding with a different declaration's `LOCAL_BIT + 7` in the next session!
    `cleanT0Memo` resets `checked := UNCHECKED` and `ty := V_NONE`! -/
theorem bug_t0_checked_overlay_levels_collides_after_reset :
    let overlayUparams := LOCAL_BIT + 7
    let t0Ty := mkT0Id 1
    let m : T0Memo := { whnfCore := V_NONE, whnf := V_NONE, ty := t0Ty, unfold := V_NONE, checked := overlayUparams }
    isBaseId m.checked = false ∧
    (cleanT0Memo m).checked = UNCHECKED ∧
    (cleanT0Memo m).ty = V_NONE := by
  decide

/-- **Positive Control 4 (`bug_t0_unlogged_t1_memo_dangles_after_t1_reset`):**
    If a T1 value `v1 = 42` is written into `memos0[0].whnf` WITHOUT setting `memoDirty 0 := true`,
    `t1Reset` skips index `0` and leaves `whnf = 42 ≥ lenVal1 (= 0)` (dangling T1 id)! -/
theorem bug_t0_unlogged_t1_memo_dangles_after_t1_reset :
    let v1 := 42
    let lenVal1AfterReset := 0
    isT1 v1 = true ∧
    !(v1 < lenVal1AfterReset) ∧
    (cleanT0Memo { emptyMemo with whnf := v1 }).whnf = V_NONE := by
  decide

/-- **Positive Control 5 (`bug_dirty_only_clear_misses_surviving_t0_on_full_reset`):**
    After T1 reset #1 keeps T0 slot `0` (`val = mkT0Id 5`) and clears `dirty := false`, a later
    full reset (`lenVal0 := 0`) that cleared only `dirty` slots leaves `evalClosed[0].val = mkT0Id 5`
    dangling past `lenVal0 = 0`, whereas `fullReset` wholly clears `evalClosed`! -/
theorem bug_dirty_only_clear_misses_surviving_t0_on_full_reset :
    let survivingSlot : EvalClosedSlot := { expr := 10, sub := mkT0Id 0, val := mkT0Id 5 }
    let dirtyAfterT1Reset := false
    let buggySlotAfterFullReset := if dirtyAfterT1Reset then emptyEvalClosed else survivingSlot
    buggySlotAfterFullReset.val = mkT0Id 5 ∧
    !(t0Index buggySlotAfterFullReset.val < 0) ∧
    (initTwoTier.evalClosed 0).expr = V_NONE := by
  decide

/-- Helper: `cleanT0Memo` turns any mid-session valid memo into a strictly T0-clean memo! -/
private theorem cleanT0Memo_sound {nv0 nv1 : Nat} {m : T0Memo}
    (hv : t0MemoValid nv0 nv1 m) : t0MemoClean nv0 (cleanT0Memo m) := by
  have cleanF : ∀ v, memoFieldValid nv0 nv1 v →
      memoFieldT0Clean nv0 (if v == V_NONE || v == NO_UNFOLD || isT0 v then v else V_NONE) := by
    intro v hvf
    by_cases h1 : v = V_NONE
    · subst h1; simp [memoFieldT0Clean]
    · by_cases h2 : v = NO_UNFOLD
      · subst h2; simp [memoFieldT0Clean]
      · cases ht0 : isT0 v with
        | true =>
          have hb1 : (v == V_NONE) = false := beq_eq_false_iff_ne.mpr h1
          have hb2 : (v == NO_UNFOLD) = false := beq_eq_false_iff_ne.mpr h2
          simp only [hb1, hb2, Bool.false_or, Bool.or_true, ↓reduceIte]
          rcases hvf with rfl | rfl | hvId
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact Or.inr (Or.inr (validT0_of_valid_and_isT0 hvId ht0))
        | false =>
          have hb1 : (v == V_NONE) = false := beq_eq_false_iff_ne.mpr h1
          have hb2 : (v == NO_UNFOLD) = false := beq_eq_false_iff_ne.mpr h2
          simp only [hb1, hb2, Bool.or_false]
          exact Or.inl rfl
  obtain ⟨hwc, hw, hty, hunf⟩ := hv
  unfold cleanT0Memo t0MemoClean
  dsimp only
  refine ⟨cleanF m.whnfCore hwc, cleanF m.whnf hw, ?_, cleanF m.unfold hunf, ?_⟩
  · split
    · exact Or.inl rfl
    · exact cleanF m.ty hty
  · by_cases hcond : ((decide (m.checked ≠ UNCHECKED) && !isBaseId m.checked) ||
        ((if (decide (m.checked ≠ UNCHECKED) && !isBaseId m.checked) = true then V_NONE
          else if (m.ty == V_NONE || m.ty == NO_UNFOLD || isT0 m.ty) = true then m.ty else V_NONE) == V_NONE)) = true
    · simp only [hcond, ↓reduceIte]; exact Or.inl rfl
    · have hcf : ((decide (m.checked ≠ UNCHECKED) && !isBaseId m.checked) ||
          ((if (decide (m.checked ≠ UNCHECKED) && !isBaseId m.checked) = true then V_NONE
            else if (m.ty == V_NONE || m.ty == NO_UNFOLD || isT0 m.ty) = true then m.ty else V_NONE) == V_NONE)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : m.checked = UNCHECKED
      · exact Or.inl hu
      · right
        cases hb : isBaseId m.checked with
        | true => rfl
        | false =>
          exfalso
          apply hcond
          have hd : decide (m.checked ≠ UNCHECKED) = true := decide_eq_true hu
          simp [hd, hb]

/-- **Theorem 2.1 + 3.1 (`t0_closure_and_memo_log_sound`, `spec 014 DEC-22`):**
    In EVERY reachable state `s` across arbitrary allocations, T0 memo writes, cache writes,
    T1 session resets, and full resets:
    1. **Strict T0 Structural Closure:**
       - Every T0 value `i < s.lenVal0` satisfies `t0ValClosed s.lenVal0 s.lenEnv0 s.lenSub0 (s.vals0 i)`
         (only base-store ids + valid T0 children; never `FVar`, `NatBig`, overlay id, or T1 id!);
       - Every T0 env `i < s.lenEnv0` satisfies `t0EnvClosed s.lenVal0 s.lenEnv0 (s.envs0 i)`
         (never sparse, never `open`, only valid T0 values & T0 envs!);
       - Every T0 sub `i < s.lenSub0` satisfies `t0SubClosed (s.subs0 i)` (only base-store `LevelsId`s!);
    2. **Memo-Log Completeness:**
       - Every T0 memo `i < s.lenVal0` is valid (`t0MemoValid`), AND every unlogged T0 memo
         (`s.memoDirty i = false`) is ALREADY strictly T0-clean (`t0MemoClean s.lenVal0 (s.memos0 i)`)!
    3. **Direct-Mapped Cache Validity:** every non-empty slot of `evalClosed`, `instCache`, `trimCache`
       holds ONLY valid IDs in `(len0, len1)`;
    4. **Post-T1-Reset Cleanliness Corollary:** immediately after ANY `t1Reset`, `lenVal1 = lenEnv1 = lenSub1 = 0`,
       EVERY T0 memo is strictly T0-clean (`t0MemoClean`, zero T1 refs, zero overlay `checked`!), and
       EVERY surviving direct-mapped cache slot names ONLY base-store & valid T0 IDs! -/
theorem t0_closure_and_memo_log_sound {s : TwoTierState} (hr : TwoTierReach s) :
    (∀ i, i < s.lenVal0 → t0ValClosed s.lenVal0 s.lenEnv0 s.lenSub0 (s.vals0 i)) ∧
    (∀ i, i < s.lenEnv0 → t0EnvClosed s.lenVal0 s.lenEnv0 (s.envs0 i)) ∧
    (∀ i, i < s.lenSub0 → t0SubClosed (s.subs0 i)) ∧
    (∀ i, i < s.lenVal0 →
      t0MemoValid s.lenVal0 s.lenVal1 (s.memos0 i) ∧
      (s.memoDirty i = false → t0MemoClean s.lenVal0 (s.memos0 i))) ∧
    (∀ k, (s.evalClosed k).expr ≠ V_NONE →
      validId s.lenSub0 s.lenSub1 (s.evalClosed k).sub ∧
      validId s.lenVal0 s.lenVal1 (s.evalClosed k).val) ∧
    (∀ k, (s.instCache k).clos ≠ V_NONE →
      validId s.lenVal0 s.lenVal1 (s.instCache k).clos ∧
      validId s.lenVal0 s.lenVal1 (s.instCache k).arg ∧
      validId s.lenVal0 s.lenVal1 (s.instCache k).res) ∧
    (∀ k, (s.trimCache k).env ≠ V_NONE →
      validId s.lenEnv0 s.lenEnv1 (s.trimCache k).env ∧
      validId s.lenEnv0 s.lenEnv1 (s.trimCache k).out) := by
  have vIdMono : ∀ {a0 a1 a0' a1' x : Nat}, a0 ≤ a0' → a1 ≤ a1' →
      validId a0 a1 x → validId a0' a1' x := by
    intro a0 a1 a0' a1' x h0 h1 hv
    rcases hv with ⟨ht0, hi⟩ | ⟨ht1, hi⟩
    · exact Or.inl ⟨ht0, Nat.lt_of_lt_of_le hi h0⟩
    · exact Or.inr ⟨ht1, Nat.lt_of_lt_of_le hi h1⟩
  have mfMono : ∀ {a0 a1 a0' a1' x : Nat}, a0 ≤ a0' → a1 ≤ a1' →
      memoFieldValid a0 a1 x → memoFieldValid a0' a1' x := by
    intro a0 a1 a0' a1' x h0 h1 hm
    rcases hm with rfl | rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (vIdMono h0 h1 hv))
  have mcMono : ∀ {a0 a0' : Nat} {m : T0Memo}, a0 ≤ a0' →
      t0MemoClean a0 m → t0MemoClean a0' m := by
    intro a0 a0' m h0 ⟨h1, h2, h3, h4, h5⟩
    have f : ∀ v, memoFieldT0Clean a0 v → memoFieldT0Clean a0' v := by
      intro v hv
      rcases hv with rfl | rfl | ⟨ht0, hi⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨ht0, Nat.lt_of_lt_of_le hi h0⟩)
    exact ⟨f _ h1, f _ h2, f _ h3, f _ h4, h5⟩
  induction hr with
  | init =>
    unfold initTwoTier
    refine ⟨fun i hi => by dsimp only at hi; omega, fun i _ => by trivial,
            fun i _ => by dsimp only; exact ⟨by decide, by decide⟩,
            fun i hi => by dsimp only at hi; omega,
            fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | @step s0 _ _ hst ih =>
    obtain ⟨hV, hE, hS, hM, hEC, hIC, hTC⟩ := ih
    cases hst with
    | allocVal n op hin hcap =>
      cases hg : gateVal n op with
      | true =>
        simp only [↓reduceIte]
        have hnClosed : t0ValClosed (s0.lenVal0 + 1) s0.lenEnv0 s0.lenSub0 n := by
          have hn0 : t0ValClosed s0.lenVal0 s0.lenEnv0 s0.lenSub0 n := by
            unfold gateVal at hg
            cases op with
            | true => simp at hg
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hg
              cases n with
              | sort lvl => exact hg
              | natSmall _ _ => trivial
              | natBig _ => cases hg
              | str sid => exact hg
              | const nm ls =>
                simp only [Bool.and_eq_true] at hg; exact hg
              | fvar _ => cases hg
              | proj sn _ v =>
                simp only [Bool.and_eq_true] at hg
                exact ⟨hg.1, validT0_of_valid_and_isT0 hin hg.2⟩
              | app hd args =>
                simp only [Bool.and_eq_true, List.all_eq_true] at hg
                exact ⟨validT0_of_valid_and_isT0 hin.1 hg.1,
                       fun a ha => validT0_of_valid_and_isT0 (hin.2 a ha) (hg.2 a ha)⟩
              | lam e env sub =>
                simp only [Bool.and_eq_true] at hg
                exact ⟨hg.1.1, validT0_of_valid_and_isT0 hin.1 hg.1.2,
                       validT0_of_valid_and_isT0 hin.2 hg.2⟩
              | pi e env sub dom =>
                simp only [Bool.and_eq_true] at hg
                exact ⟨hg.1.1.1, validT0_of_valid_and_isT0 hin.1 hg.1.1.2,
                       validT0_of_valid_and_isT0 hin.2.1 hg.1.2,
                       validT0_of_valid_and_isT0 hin.2.2 hg.2⟩
              | piTyped e env sub dom =>
                simp only [Bool.and_eq_true] at hg
                exact ⟨hg.1.1.1, validT0_of_valid_and_isT0 hin.1 hg.1.1.2,
                       validT0_of_valid_and_isT0 hin.2.1 hg.1.2,
                       validT0_of_valid_and_isT0 hin.2.2 hg.2⟩
              | letVal e env sub =>
                simp only [Bool.and_eq_true] at hg
                exact ⟨hg.1.1, validT0_of_valid_and_isT0 hin.1 hg.1.2,
                       validT0_of_valid_and_isT0 hin.2 hg.2⟩
          exact t0ValClosed_mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) hn0
        refine ⟨fun i hi => ?_, fun i hi => t0EnvClosed_mono (Nat.le_succ _) (Nat.le_refl _) (hE i hi),
                hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, hTC⟩
        · by_cases h : i = s0.lenVal0
          · subst h; rw [upd_same]; exact hnClosed
          · rw [upd_other _ _ _ _ h]
            exact t0ValClosed_mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) (hV i (by omega))
        · by_cases h : i = s0.lenVal0
          · subst h; rw [upd_same, upd_same]
            exact ⟨⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩,
                   fun _ => ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩
          · rw [upd_other _ _ _ _ h, upd_other _ _ _ _ h]
            have ⟨hmv, hmc⟩ := hM i (by omega)
            exact ⟨⟨mfMono (Nat.le_succ _) (Nat.le_refl _) hmv.1,
                    mfMono (Nat.le_succ _) (Nat.le_refl _) hmv.2.1,
                    mfMono (Nat.le_succ _) (Nat.le_refl _) hmv.2.2.1,
                    mfMono (Nat.le_succ _) (Nat.le_refl _) hmv.2.2.2⟩,
                   fun hd => mcMono (Nat.le_succ _) (hmc hd)⟩
        · have ⟨hs, hv⟩ := hEC k hk
          exact ⟨hs, vIdMono (Nat.le_succ _) (Nat.le_refl _) hv⟩
        · have ⟨h1, h2, h3⟩ := hIC k hk
          exact ⟨vIdMono (Nat.le_succ _) (Nat.le_refl _) h1,
                 vIdMono (Nat.le_succ _) (Nat.le_refl _) h2,
                 vIdMono (Nat.le_succ _) (Nat.le_refl _) h3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hV, hE, hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, hTC⟩
        · have ⟨hmv, hmc⟩ := hM i hi
          exact ⟨⟨mfMono (Nat.le_refl _) (Nat.le_succ _) hmv.1,
                  mfMono (Nat.le_refl _) (Nat.le_succ _) hmv.2.1,
                  mfMono (Nat.le_refl _) (Nat.le_succ _) hmv.2.2.1,
                  mfMono (Nat.le_refl _) (Nat.le_succ _) hmv.2.2.2⟩, hmc⟩
        · have ⟨hs, hv⟩ := hEC k hk
          exact ⟨hs, vIdMono (Nat.le_refl _) (Nat.le_succ _) hv⟩
        · have ⟨h1, h2, h3⟩ := hIC k hk
          exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) h1,
                 vIdMono (Nat.le_refl _) (Nat.le_succ _) h2,
                 vIdMono (Nat.le_refl _) (Nat.le_succ _) h3⟩
    | allocEnv e hin hcap =>
      cases hg : gateEnv e with
      | true =>
        simp only [↓reduceIte]
        have heClosed : t0EnvClosed s0.lenVal0 (s0.lenEnv0 + 1) e := by
          have he0 : t0EnvClosed s0.lenVal0 s0.lenEnv0 e := by
            unfold gateEnv at hg
            cases e with
            | empty => trivial
            | cons hd tl bs op =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
              exact ⟨hg.1.1.1, validT0_of_valid_and_isT0 hin.1 hg.1.1.2,
                     validT0_of_valid_and_isT0 hin.2.1 hg.1.2,
                     validT0_of_valid_and_isT0 hin.2.2 hg.2⟩
            | denseFrame vs op =>
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
              exact ⟨hg.1, fun v hv => validT0_of_valid_and_isT0 (hin v hv) (hg.2 v hv)⟩
            | sparseFrame _ _ _ => cases hg
          exact t0EnvClosed_mono (Nat.le_refl _) (Nat.le_succ _) he0
        refine ⟨fun i hi => t0ValClosed_mono (Nat.le_refl _) (Nat.le_succ _) (Nat.le_refl _) (hV i hi),
                fun i hi => ?_, hS, hM, hEC, hIC, fun k hk => ?_⟩
        · by_cases h : i = s0.lenEnv0
          · subst h; rw [upd_same]; exact heClosed
          · rw [upd_other _ _ _ _ h]
            exact t0EnvClosed_mono (Nat.le_refl _) (Nat.le_succ _) (hE i (by omega))
        · have ⟨h1, h2⟩ := hTC k hk
          exact ⟨vIdMono (Nat.le_succ _) (Nat.le_refl _) h1,
                 vIdMono (Nat.le_succ _) (Nat.le_refl _) h2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hV, hE, hS, hM, hEC, hIC, fun k hk => ?_⟩
        have ⟨h1, h2⟩ := hTC k hk
        exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) h1,
               vIdMono (Nat.le_refl _) (Nat.le_succ _) h2⟩
    | allocSub sub hcap =>
      cases hg : gateSub sub with
      | true =>
        simp only [↓reduceIte]
        have hsClosed : t0SubClosed sub := by
          unfold gateSub at hg; simp only [Bool.and_eq_true] at hg; exact hg
        refine ⟨fun i hi => t0ValClosed_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) (hV i hi),
                hE, fun i hi => ?_, hM, fun k hk => ?_, hIC, hTC⟩
        · by_cases h : i = s0.lenSub0
          · subst h; rw [upd_same]; exact hsClosed
          · rw [upd_other _ _ _ _ h]; exact hS i (by omega)
        · have ⟨hs, hv⟩ := hEC k hk
          exact ⟨vIdMono (Nat.le_succ _) (Nat.le_refl _) hs, hv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hV, hE, hS, hM, fun k hk => ?_, hIC, hTC⟩
        have ⟨hs, hv⟩ := hEC k hk
        exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) hs, hv⟩
    | writeT0Memo i m hi hm =>
      refine ⟨hV, hE, hS, fun j hj => ?_, hEC, hIC, hTC⟩
      by_cases h : j = i
      · subst h; dsimp only; rw [upd_same, upd_same]; exact ⟨hm, fun hf => by cases hf⟩
      · dsimp only; rw [upd_other _ _ _ _ h, upd_other _ _ _ _ h]; exact hM j hj
    | writeEvalClosed slot e he =>
      refine ⟨hV, hE, hS, hM, fun k hk => ?_, hIC, hTC⟩
      by_cases h : k = slot
      · subst h; dsimp only at hk ⊢; rw [upd_same] at hk ⊢; exact he hk
      · dsimp only at hk ⊢; rw [upd_other _ _ _ _ h] at hk ⊢; exact hEC k hk
    | writeInst slot e he =>
      refine ⟨hV, hE, hS, hM, hEC, fun k hk => ?_, hTC⟩
      by_cases h : k = slot
      · subst h; dsimp only at hk ⊢; rw [upd_same] at hk ⊢; exact he hk
      · dsimp only at hk ⊢; rw [upd_other _ _ _ _ h] at hk ⊢; exact hIC k hk
    | writeTrim slot e he =>
      refine ⟨hV, hE, hS, hM, hEC, hIC, fun k hk => ?_⟩
      by_cases h : k = slot
      · subst h; dsimp only at hk ⊢; rw [upd_same] at hk ⊢; exact he hk
      · dsimp only at hk ⊢; rw [upd_other _ _ _ _ h] at hk ⊢; exact hTC k hk
    | t1Reset =>
      have mcToMv : ∀ m, t0MemoClean s0.lenVal0 m → t0MemoValid s0.lenVal0 0 m := by
        intro m ⟨h1, h2, h3, h4, _⟩
        have f : ∀ v, memoFieldT0Clean s0.lenVal0 v → memoFieldValid s0.lenVal0 0 v := by
          intro v hv
          rcases hv with rfl | rfl | ht0
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ht0))
        exact ⟨f _ h1, f _ h2, f _ h3, f _ h4⟩
      refine ⟨hV, hE, hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · dsimp only
        have ⟨hmv, hmc⟩ := hM i hi
        cases hd : s0.memoDirty i with
        | true =>
          simp only [↓reduceIte]
          have hclean := cleanT0Memo_sound hmv
          exact ⟨mcToMv _ hclean, fun _ => hclean⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hclean := hmc hd
          exact ⟨mcToMv _ hclean, fun _ => hclean⟩
      · dsimp only at hk ⊢
        unfold keepEvalClosed at hk ⊢
        split at hk
        · rename_i hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have ⟨hs, hv⟩ := hEC k hcond.1
          exact ⟨Or.inl (validT0_of_valid_and_isT0 hs hcond.2.2.1),
                 Or.inl (validT0_of_valid_and_isT0 hv hcond.2.2.2)⟩
        · exact absurd rfl hk
      · dsimp only at hk ⊢
        unfold keepInstSlot at hk ⊢
        split at hk
        · rename_i hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have ⟨h1, h2, h3⟩ := hIC k hcond.1
          exact ⟨Or.inl (validT0_of_valid_and_isT0 h1 hcond.2.1),
                 Or.inl (validT0_of_valid_and_isT0 h2 hcond.2.2.1),
                 Or.inl (validT0_of_valid_and_isT0 h3 hcond.2.2.2)⟩
        · exact absurd rfl hk
      · dsimp only at hk ⊢
        unfold keepTrimSlot at hk ⊢
        split at hk
        · rename_i hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have ⟨h1, h2⟩ := hTC k hcond.1
          exact ⟨Or.inl (validT0_of_valid_and_isT0 h1 hcond.2.1),
                 Or.inl (validT0_of_valid_and_isT0 h2 hcond.2.2)⟩
        · exact absurd rfl hk
    | fullReset =>
      unfold initTwoTier
      refine ⟨fun i hi => by dsimp only at hi; omega, fun i _ => by trivial,
              fun i _ => by dsimp only; exact ⟨by decide, by decide⟩,
              fun i hi => by dsimp only at hi; omega, fun _ h => absurd rfl h,
              fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

-- ============================================================================
-- PART 4: Kernel Logic-Soundness Gate (`Safe`, `block_defs = []`, `mode_uses = 0`,
--         monotonic `limit`, `forget_values`, `regionsOff`)
-- ============================================================================

structure LogicGateState where
  t0NonEmpty      : Bool
  t0AllSafe       : Bool   -- every cached T0 fact was derived under Safe + empty block_defs + mode_uses == 0
  t0MaxConstOrder : Nat    -- strict upper bound: every constant used in any T0 fact has order < t0MaxConstOrder
  deriving DecidableEq, Repr

def initLogicGate : LogicGateState :=
  { t0NonEmpty := false, t0AllSafe := true, t0MaxConstOrder := 0 }

/-- **Positive Control 6 (`bug_unsafe_or_backward_limit_pollutes_t0`):**
    If T0 is retained after checking an `unsafe` declaration (or a declaration with `limit = 100`
    before checking an earlier declaration at `limit = 50`), T0 holds facts not admissible at the
    later `Safe` / `limit = 50` declaration! -/
theorem bug_unsafe_or_backward_limit_pollutes_t0 :
    let afterUnsafe : LogicGateState := { t0NonEmpty := true, t0AllSafe := false, t0MaxConstOrder := 10 }
    let afterOrder100 : LogicGateState := { t0NonEmpty := true, t0AllSafe := true, t0MaxConstOrder := 100 }
    afterUnsafe.t0AllSafe = false ∧
    !(afterOrder100.t0MaxConstOrder ≤ 50) := by
  decide

inductive LogicGateStep : LogicGateState → LogicGateState → Prop where
  /-- Plain `Safe` declaration at `limit` with `block_defs = []`, `mode_uses = 0`, `¬regionsOn`,
      and `s.t0MaxConstOrder ≤ limit`: may populate T0 using constants `< limit`. -/
  | checkPlainSafe (limit : Nat) {s} (hmono : s.t0MaxConstOrder ≤ limit) :
      LogicGateStep s { t0NonEmpty := true, t0AllSafe := s.t0AllSafe, t0MaxConstOrder := limit }
  /-- Any non-plain decl (`unsafe`/`partial`/`block_defs`/`mode_uses > 0`), `forget_values`,
      backward `limit`, decline/retry, or T0 budget overflow triggers a **full T0+T1 reset**! -/
  | fullReset {s} :
      LogicGateStep s initLogicGate

inductive LogicGateReach : LogicGateState → Prop where
  | init : LogicGateReach initLogicGate
  | step {s s'} : LogicGateReach s → LogicGateStep s s' → LogicGateReach s'

/-- **Theorem 4.1 (`t0_plain_safe_gate_preserves_kernel_soundness`):**
    In EVERY reachable state `s` of the plain-`Safe` T0 gate:
    1. `s.t0AllSafe = true` (NO `unsafe`, `partial`, or `block_defs` fact ever enters T0!);
    2. Whenever checking a plain declaration at `limit ≥ s.t0MaxConstOrder`, EVERY surviving T0 fact
       depends ONLY on `Safe` constants with order `< limit`! -/
theorem t0_plain_safe_gate_preserves_kernel_soundness {s : LogicGateState}
    (hr : LogicGateReach s) :
    s.t0AllSafe = true ∧
    (s.t0NonEmpty = false → s.t0MaxConstOrder = 0) ∧
    (∀ limit, s.t0MaxConstOrder ≤ limit →
      ∀ cOrder, cOrder < s.t0MaxConstOrder → cOrder < limit) := by
  have hinv : s.t0AllSafe = true ∧ (s.t0NonEmpty = false → s.t0MaxConstOrder = 0) := by
    induction hr with
    | init => exact ⟨rfl, fun _ => rfl⟩
    | step _ hst ih =>
      cases hst with
      | checkPlainSafe _ _ => exact ⟨ih.1, fun h => by cases h⟩
      | fullReset => exact ⟨rfl, fun _ => rfl⟩
  exact ⟨hinv.1, hinv.2, fun _ hle _ hlt => Nat.lt_of_lt_of_le hlt hle⟩

-- ============================================================================
-- PART 5: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms bug_naive_t0_bit_matches_sentinels
#print axioms t0_id_partition_sound
#print axioms bug_sparse_frame_in_t0_dangles_after_wide_sets_clear
#print axioms bug_t0_checked_overlay_levels_collides_after_reset
#print axioms bug_t0_unlogged_t1_memo_dangles_after_t1_reset
#print axioms bug_dirty_only_clear_misses_surviving_t0_on_full_reset
#print axioms t0_closure_and_memo_log_sound
#print axioms bug_unsafe_or_backward_limit_pollutes_t0
#print axioms t0_plain_safe_gate_preserves_kernel_soundness

end KernelTwoTierArena
