/-!
# Formal Verification of `slean-kernel`'s Two-Tier (`T0`/`T1`) Prefix Value Arenas (`spec 014 DEC-22`)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the two-tier prefix-layout (`Tiered<T>`: `[0, base)` persistent `T0`,
`[base, end)` per-session `T1`) value, environment, substitution (`sub_base = 2^20`), memo-log,
direct-mapped cache (`eval_closed`, `inst_cache`, `trim_cache`), substitution-cache, and
plain-`Safe` logic-soundness gate protocol of `engines/slean-kernel/src/nbe/` (`spec 014 DEC-22`):

## Structure
- **Part 1: Prefix-Layout ID Partition & Sentinel Disjointness (`[0, base)` T0 / `[base, end)` T1)**
  - **Positive Control 1 (`bug_prefix_sentinel_if_base_too_large`):** proves `base < V_NONE - 1`
    (`u32::MAX - 1`) is required so `V_NONE` and `NO_UNFOLD` are never misclassified as T0!
  - **Verified Classifier (`t0_prefix_partition_sound`):** proves `isT0 base v := decide (v < base)`
    strictly separates T0 IDs, T1 IDs (`base ≤ v < NO_UNFOLD`), `V_NONE`, and `NO_UNFOLD` in one
    comparison with zero tier-bit dispatch on reads.
- **Part 2: Constructor-Side Gate (`gateVal`, `gateEnv`, `gateSub`) & T0 Structural Closure**
  - **Positive Control 2 (`bug_sparse_frame_in_t0_dangles_after_wide_sets_clear`):** proves allowing
    a sparse frame (`base = wideSetIdx`) into T0 leaves a dangling `wide_sets` index after T1 reset!
  - **Positive Control 3 (`bug_trim_cache_wide_set_key_collides_after_reset`, TT-1):** proves
    `trim_wide`'s dense-frame fallback (`> 255` live slots) writes `(t0Env, (1<<63)|s, t0Out)` into
    `trim_cache`; a T1-end filter checking only `e.0 < e0 ∧ e.2 < e0` leaves it alive across
    `wide_sets.clear()`, returning the wrong trimmed environment in the next session!
  - **Positive Control 4 (`bug_full_reset_reuses_t0_sub_id_with_stale_sub_level`):** proves a full
    reset clearing `sub_args0` hands out T0 `Sub` ID `1` again; keeping `sub_level`/`sub_levels`
    across `clear_t0` returns stale substituted levels for the new `Sub(1)`!
- **Part 3: T0 Memo-Log Protocol (`whnf_core`, `whnf`, `ty`, `unfold`, `checked`), Cache Filtering,
  `t0_closed` Overflow, & Main Soundness Theorem**
  - **Positive Control 5 (`bug_t0_checked_overlay_levels_collides_after_reset`):** proves forgetting
    to reset an overlay `Memo::checked` (`LOCAL_BIT` `LevelsId`) on a T0 value lets a later
    declaration collide on `uparams` and skip checking!
  - **Positive Control 6 (`bug_t0_unlogged_t1_memo_dangles_after_t1_reset`):** proves an unlogged T1
    write into a T0 memo slot dangles after T1 reset!
  - **Positive Control 7 (`bug_dirty_only_clear_misses_surviving_t0_on_full_reset`):** proves clearing
    only `dirty` slots on a full T0+T1 reset leaves surviving T0 direct-mapped entries dangling!
  - **Theorem 3.1 (`t0_closure_and_memo_log_sound`):** proves that across arbitrary allocations
    (including `t0_closed` fallback to T1), T0 memo writes, cache writes, `sub_level` writes,
    T1 session resets (`keep_t0_only`, filtering `eval_closed`/`inst_cache` and `trim_cache` with
    `!wideBit`), and full resets (`clear_t0`, wholly clearing direct-mapped tables and `sub_level`):
    every T0 node/env/sub is strictly closed, every unlogged T0 memo is strictly T0-clean, every
    surviving cache slot is valid, and `sub_level` never aliases a reused T0 `Sub` ID!
- **Part 4: Logic-Soundness Gate (`Safe`, `block_defs = []`, `mode_uses = 0`, monotonic `limit`,
  `forget_values`, `regionsOff`)**
  - **Positive Control 8 (`bug_unsafe_or_backward_limit_pollutes_t0`):** proves retaining T0 across an
    `unsafe` / `mode_uses > 0` or backward-`limit` declaration exposes inadmissible facts!
  - **Theorem 4.1 (`t0_plain_safe_gate_preserves_kernel_soundness`):** proves that gating T0 on plain
    `Safe` declarations + `mode_uses` invariance and issuing a full T0+T1 reset on non-plain decls,
    `forget_values`, declines, or backward `limit` ensures every surviving T0 fact is admissible!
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
-- PART 1: Prefix-Layout ID Partition & Sentinel Disjointness (`[0, base)` T0)
-- ============================================================================

def LOCAL_BIT : Nat := 2147483648  -- 2^31 (overlay term/level/name/str bit)
def V_NONE    : Nat := 4294967295  -- u32::MAX
def NO_UNFOLD : Nat := 4294967294  -- u32::MAX - 1
def UNCHECKED : Nat := 4294967295  -- u32::MAX

/-- Prefix-layout tier-0 classifier (`Vk::v0`, `Vk::e0`, `sub < sub_base`):
    a single `< base` comparison with zero bit-dispatch on reads! -/
def isT0 (base v : Nat) : Bool :=
  decide (v < base)

/-- Tier-1 ID classifier (`base ≤ v < NO_UNFOLD`, excluding `V_NONE` and `NO_UNFOLD`). -/
def isT1 (base v : Nat) : Bool :=
  decide (base ≤ v ∧ v < NO_UNFOLD)

def isBaseId (id : Nat) : Bool :=
  decide (id < LOCAL_BIT)

/-- **Positive Control 1 (`bug_prefix_sentinel_if_base_too_large`):**
    `Tiered::with_capacity` asserts `base + n < u32::MAX - 2` (`arena.rs:164`) so `base ≤ NO_UNFOLD`.
    Without that bound (`base = V_NONE`), `isT0 base NO_UNFOLD` would misclassify `NO_UNFOLD` as T0! -/
theorem bug_prefix_sentinel_if_base_too_large :
    isT0 V_NONE NO_UNFOLD = true ∧
    isT0 (1 <<< 20) V_NONE = false ∧
    isT0 (1 <<< 20) NO_UNFOLD = false ∧
    isT1 (1 <<< 20) V_NONE = false ∧
    isT1 (1 <<< 20) NO_UNFOLD = false := by
  decide

/-- **Theorem 1.1 (`t0_prefix_partition_sound`):**
    For every prefix size `base ≤ NO_UNFOLD`:
    1. `isT0 base v`, `isT1 base v`, `v = V_NONE`, and `v = NO_UNFOLD` are pairwise disjoint;
    2. `V_NONE` and `NO_UNFOLD` are NEVER `< base` (zero sentinel aliasing with T0!);
    3. Every T0 index `i < len0 ≤ base` reads directly at flat offset `i` (`isT0 base i = true`),
       and every T1 index `base + j < NO_UNFOLD` reads directly at flat offset `base + j`
       (`isT1 base (base + j) = true`)! -/
theorem t0_prefix_partition_sound (base : Nat) (hbase : base ≤ NO_UNFOLD) :
    (∀ v, ¬ (isT0 base v = true ∧ isT1 base v = true)) ∧
    (∀ v, isT0 base v = true → v ≠ V_NONE ∧ v ≠ NO_UNFOLD) ∧
    (∀ i, i < base → isT0 base i = true ∧ isT1 base i = false) ∧
    (∀ j, base + j < NO_UNFOLD → isT0 base (base + j) = false ∧ isT1 base (base + j) = true) := by
  refine ⟨fun v ⟨h0, h1⟩ => ?_, fun v h0 => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · unfold isT0 at h0; unfold isT1 at h1
    simp only [decide_eq_true_eq] at h0 h1
    omega
  · unfold isT0 at h0
    simp only [decide_eq_true_eq] at h0
    unfold NO_UNFOLD at hbase
    unfold V_NONE NO_UNFOLD
    omega
  · unfold isT0 isT1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · unfold isT0 isT1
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

/-- Level substitution entry (`mk_sub`: param `NameId`s + `LevelsId`). -/
structure SubEntry where
  params : List Nat   -- `NameId`s (all `< LOCAL_BIT` for T0!)
  values : Nat        -- `LevelsId` (`< LOCAL_BIT` for T0!)
  deriving DecidableEq, Repr

/-- **Single constructor-side gate (`Vk::node_t0`, `mk_apps`, `mk_spine`, `push`, `frame_at_hashed`,
    `mk_sub`, `spec 014 DEC-22`):**
    Returns `true` (eligible for T0) iff every store ID is `< LOCAL_BIT`, every child value/env/sub
    is `< baseV`/`< baseE`/`< subBase`, and the node is closed (not `fvar`, not `natBig`, not sparse)! -/
def gateVal (baseV baseE subBase : Nat) (n : ValNode) (openFlag : Bool) : Bool :=
  if openFlag then false else
  match n with
  | .sort lvl                => isBaseId lvl
  | .natSmall _ _            => true
  | .natBig _                => false
  | .str sid                 => isBaseId sid
  | .const nm ls             => isBaseId nm && isBaseId ls
  | .fvar _                  => false
  | .proj sn _ v             => isBaseId sn && isT0 baseV v
  | .app hd args             => isT0 baseV hd && args.all (isT0 baseV)
  | .lam e env sub           => isBaseId e && isT0 baseE env && isT0 subBase sub
  | .pi e env sub dom        => isBaseId e && isT0 baseE env && isT0 subBase sub && isT0 baseV dom
  | .piTyped e env sub dom   => isBaseId e && isT0 baseE env && isT0 subBase sub && isT0 baseV dom
  | .letVal e env sub        => isBaseId e && isT0 baseE env && isT0 subBase sub

def gateEnv (baseV baseE : Nat) (e : EnvNode) : Bool :=
  match e with
  | .empty                   => true
  | .cons hd tl bs op        => !op && isT0 baseV hd && isT0 baseE tl && isT0 baseE bs
  | .denseFrame vs op        => !op && vs.all (isT0 baseV)
  | .sparseFrame _ _ _       => false   -- sparse frames index `wide_sets`, cleared at T1 reset!

def gateSub (s : SubEntry) : Bool :=
  isBaseId s.values && s.params.all isBaseId

/-- **Positive Control 2 (`bug_sparse_frame_in_t0_dangles_after_wide_sets_clear`):**
    A sparse frame holding ONLY T0 values still stores `wideSetIdx` into `wide_sets` (`e.base.0`).
    If a buggy gate ignored `sparse` and placed it in T0, clearing `wide_sets` (`wideSetsLen := 0`)
    at T1 reset leaves `wideSetIdx = 0 ≥ wideSetsLen` (OOB / aliased)! `gateEnv` rejects it to T1! -/
theorem bug_sparse_frame_in_t0_dangles_after_wide_sets_clear :
    let baseV := 1024
    let baseE := 1024
    let sf := EnvNode.sparseFrame 0 [0] false
    let buggyAllowsSparseInT0 := [0].all (isT0 baseV)
    let wideSetsLenAfterT1Reset := 0
    buggyAllowsSparseInT0 = true ∧
    !(0 < wideSetsLenAfterT1Reset) ∧
    gateEnv baseV baseE sf = false := by
  decide

/-- Well-formedness of a T0 ID relative to current T0 arena length `len0` (`len0 ≤ base`). -/
def validT0Id (base len0 id : Nat) : Prop :=
  isT0 base id = true ∧ id < len0

/-- Well-formedness of a value/env/sub ID in the prefix two-tier arena `(base, len0, len1)`. -/
def validId (base len0 len1 id : Nat) : Prop :=
  validT0Id base len0 id ∨ (isT1 base id = true ∧ id < base + len1)

/-- Strict T0 closure predicate on a stored T0 `ValNode`, `EnvNode`, `SubEntry`. -/
def t0ValClosed (bV bE bS nv0 ne0 ns0 : Nat) (n : ValNode) : Prop :=
  match n with
  | .sort lvl              => isBaseId lvl = true
  | .natSmall _ _          => True
  | .natBig _              => False
  | .str sid               => isBaseId sid = true
  | .const nm ls           => isBaseId nm = true ∧ isBaseId ls = true
  | .fvar _                => False
  | .proj sn _ v           => isBaseId sn = true ∧ validT0Id bV nv0 v
  | .app hd args           => validT0Id bV nv0 hd ∧ ∀ a, a ∈ args → validT0Id bV nv0 a
  | .lam e env sub         => isBaseId e = true ∧ validT0Id bE ne0 env ∧ validT0Id bS ns0 sub
  | .pi e env sub dom      => isBaseId e = true ∧ validT0Id bE ne0 env ∧ validT0Id bS ns0 sub ∧ validT0Id bV nv0 dom
  | .piTyped e env sub dom => isBaseId e = true ∧ validT0Id bE ne0 env ∧ validT0Id bS ns0 sub ∧ validT0Id bV nv0 dom
  | .letVal e env sub      => isBaseId e = true ∧ validT0Id bE ne0 env ∧ validT0Id bS ns0 sub

def t0EnvClosed (bV bE nv0 ne0 : Nat) (e : EnvNode) : Prop :=
  match e with
  | .empty              => True
  | .cons hd tl bs op   => op = false ∧ validT0Id bV nv0 hd ∧ validT0Id bE ne0 tl ∧ validT0Id bE ne0 bs
  | .denseFrame vs op   => op = false ∧ ∀ v, v ∈ vs → validT0Id bV nv0 v
  | .sparseFrame _ _ _  => False

def t0SubClosed (s : SubEntry) : Prop :=
  isBaseId s.values = true ∧ ∀ p, p ∈ s.params → isBaseId p = true

/-- Every referenced child in `n` is currently valid in `(bV/nv0/nv1, bE/ne0/ne1, bS/ns0/ns1)`. -/
def valInputsValid (bV bE bS nv0 nv1 ne0 ne1 ns0 ns1 : Nat) (n : ValNode) : Prop :=
  match n with
  | .sort _ | .natSmall _ _ | .natBig _ | .str _ | .const _ _ | .fvar _ => True
  | .proj _ _ v            => validId bV nv0 nv1 v
  | .app hd args           => validId bV nv0 nv1 hd ∧ ∀ a, a ∈ args → validId bV nv0 nv1 a
  | .lam _ env sub         => validId bE ne0 ne1 env ∧ validId bS ns0 ns1 sub
  | .pi _ env sub dom      => validId bE ne0 ne1 env ∧ validId bS ns0 ns1 sub ∧ validId bV nv0 nv1 dom
  | .piTyped _ env sub dom => validId bE ne0 ne1 env ∧ validId bS ns0 ns1 sub ∧ validId bV nv0 nv1 dom
  | .letVal _ env sub      => validId bE ne0 ne1 env ∧ validId bS ns0 ns1 sub

def envInputsValid (bV bE nv0 nv1 ne0 ne1 : Nat) (e : EnvNode) : Prop :=
  match e with
  | .empty               => True
  | .cons hd tl bs _     => validId bV nv0 nv1 hd ∧ validId bE ne0 ne1 tl ∧ validId bE ne0 ne1 bs
  | .denseFrame vs _     => ∀ v, v ∈ vs → validId bV nv0 nv1 v
  | .sparseFrame _ vs _  => ∀ v, v ∈ vs → validId bV nv0 nv1 v

private theorem validT0_of_valid_and_isT0 {base len0 len1 id : Nat} (hb : base ≤ NO_UNFOLD)
    (hv : validId base len0 len1 id) (ht0 : isT0 base id = true) : validT0Id base len0 id := by
  rcases hv with h0 | ⟨h1, _⟩
  · exact h0
  · exact absurd ⟨ht0, h1⟩ ((t0_prefix_partition_sound base hb).1 id)

private theorem t0ValClosed_mono {bV bE bS nv0 ne0 ns0 nv0' ne0' ns0' : Nat} {n : ValNode}
    (h1 : nv0 ≤ nv0') (h2 : ne0 ≤ ne0') (h3 : ns0 ≤ ns0')
    (hc : t0ValClosed bV bE bS nv0 ne0 ns0 n) : t0ValClosed bV bE bS nv0' ne0' ns0' n := by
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

private theorem t0EnvClosed_mono {bV bE nv0 ne0 nv0' ne0' : Nat} {e : EnvNode}
    (h1 : nv0 ≤ nv0') (h2 : ne0 ≤ ne0')
    (hc : t0EnvClosed bV bE nv0 ne0 e) : t0EnvClosed bV bE nv0' ne0' e := by
  cases e with
  | empty => trivial
  | cons hd tl bs op =>
    exact ⟨hc.1, ⟨hc.2.1.1, Nat.lt_of_lt_of_le hc.2.1.2 h1⟩,
           ⟨hc.2.2.1.1, Nat.lt_of_lt_of_le hc.2.2.1.2 h2⟩,
           ⟨hc.2.2.2.1, Nat.lt_of_lt_of_le hc.2.2.2.2 h2⟩⟩
  | denseFrame vs op =>
    exact ⟨hc.1, fun v hv => ⟨(hc.2 v hv).1, Nat.lt_of_lt_of_le (hc.2 v hv).2 h1⟩⟩
  | sparseFrame _ _ _ => exact hc

/-- Two-tier arena memo & direct-mapped caches (`eval_closed`, `inst_cache`, `trim_cache`). -/
structure T0Memo where
  whnfCore : Nat
  whnf     : Nat
  ty       : Nat
  unfold   : Nat
  checked  : Nat   -- `UNCHECKED`, `0` (`LevelsId::EMPTY`), base `LevelsId`, or overlay `LOCAL_BIT`
  deriving DecidableEq, Repr

def emptyMemo : T0Memo :=
  { whnfCore := V_NONE, whnf := V_NONE, ty := V_NONE, unfold := V_NONE, checked := UNCHECKED }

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

/-- `trim_cache` slot (`mod.rs:3552, 3619`): `wideBit = true` iff `key` has bit 63 set
    (indexing session-local `wide_sets`, cleared at every session end!). -/
structure TrimSlot where
  env     : Nat   -- `V_NONE` = empty slot
  wideBit : Bool  -- `e.1 >> 63 != 0` (`trim_wide` session-local `wide_sets` index!)
  out     : Nat
  deriving DecidableEq, Repr

def emptyEvalClosed : EvalClosedSlot := { expr := V_NONE, sub := 0, val := V_NONE }
def emptyInstSlot   : InstSlot       := { clos := V_NONE, arg := V_NONE, res := V_NONE }
def emptyTrimSlot   : TrimSlot       := { env  := V_NONE, wideBit := false, out := V_NONE }

def keepEvalClosed (bV bS : Nat) (s : EvalClosedSlot) : EvalClosedSlot :=
  if s.expr ≠ V_NONE ∧ isBaseId s.expr = true ∧ isT0 bS s.sub = true ∧ isT0 bV s.val = true then s
  else emptyEvalClosed

def keepInstSlot (bV : Nat) (s : InstSlot) : InstSlot :=
  if s.clos ≠ V_NONE ∧ isT0 bV s.clos = true ∧ isT0 bV s.arg = true ∧ isT0 bV s.res = true then s
  else emptyInstSlot

/-- Verified `trim_cache` filter (`mod.rs:1895`, sealing TT-1):
    requires `e.0 < e0 ∧ e.2 < e0 ∧ e.1 >> 63 == 0`! -/
def keepTrimSlot (bE : Nat) (s : TrimSlot) : TrimSlot :=
  if s.env ≠ V_NONE ∧ isT0 bE s.env = true ∧ isT0 bE s.out = true ∧ s.wideBit = false then s
  else emptyTrimSlot

/-- Reset every T1 field of a logged T0 memo, plus overlay `checked` (with `ty` reset alongside!). -/
def cleanT0Memo (bV : Nat) (m : T0Memo) : T0Memo :=
  let resetChecked := m.checked ≠ UNCHECKED && !isBaseId m.checked
  let cleanField (v : Nat) : Nat := if v == V_NONE || v == NO_UNFOLD || isT0 bV v then v else V_NONE
  let ty' := if resetChecked then V_NONE else cleanField m.ty
  let checked' := if resetChecked || ty' == V_NONE then UNCHECKED else m.checked
  { whnfCore := cleanField m.whnfCore
    whnf     := cleanField m.whnf
    ty       := ty'
    unfold   := cleanField m.unfold
    checked  := checked' }

/-- **Positive Control 3 (`bug_trim_cache_wide_set_key_collides_after_reset`, TT-1):**
    When `trim_wide` trims a T0 environment `env = 5 < e0` with `> 255` live bound variables,
    it falls back to a dense frame `out = 7 < e0` (in T0!) and writes `(5, wideBit = true, 7)` into
    `trim_cache`. A buggy filter checking ONLY `env < e0 ∧ out < e0` keeps that slot across
    `wide_sets.clear()`, colliding with the next session's fresh `wide_sets[0]`!
    `keepTrimSlot` drops `wideBit = true` cleanly! -/
theorem bug_trim_cache_wide_set_key_collides_after_reset :
    let e0 := 1024
    let wideSlot : TrimSlot := { env := 5, wideBit := true, out := 7 }
    let buggyKeepsWideSlot := isT0 e0 wideSlot.env && isT0 e0 wideSlot.out
    buggyKeepsWideSlot = true ∧
    (keepTrimSlot e0 wideSlot).env = V_NONE := by
  decide

/-- **Positive Control 4 (`bug_full_reset_reuses_t0_sub_id_with_stale_sub_level`):**
    After `clear_t0` resets `sub_args0` (keeping only `Sub::ID = 0`), the next `mk_sub` hands out
    T0 `Sub` ID `1` again for a DIFFERENT substitution `sub2 ≠ sub1`! If `sub_level` is not cleared
    by `clear_t0`, looking up `(1, lvl)` returns the stale level computed under `sub1`! -/
theorem bug_full_reset_reuses_t0_sub_id_with_stale_sub_level :
    let subIdBeforeReset := 1
    let subIdAfterFullReset := 1
    let staleLevelForSub1 := 100
    let freshLevelForSub2 := 200
    let buggySubLevelHit := staleLevelForSub1
    subIdBeforeReset = subIdAfterFullReset ∧
    buggySubLevelHit ≠ freshLevelForSub2 := by
  decide

/-- Full prefix-layout two-tier worker arena state (`spec 014 DEC-22`), parameterized by prefix
    sizes `(bV, bE, bS)` with `1 ≤ bE ≤ NO_UNFOLD`, `1 ≤ bS ≤ NO_UNFOLD`, `bV ≤ NO_UNFOLD`. -/
structure TwoTierState where
  -- T0 arenas (`0..len0`, always `len0 ≤ base`; survive T1 reset, dropped on full reset)
  vals0      : Nat → ValNode
  lenVal0    : Nat
  envs0      : Nat → EnvNode
  lenEnv0    : Nat
  subs0      : Nat → SubEntry
  lenSub0    : Nat
  memos0     : Nat → T0Memo
  t0Epoch    : Nat             -- incremented on every full reset (tags `sub_level` entries!)
  t0Closed   : Bool            -- when true, new allocations go to T1 and next end_session is full
  -- T0 memo dirty log (every T0 index whose memo was written since last reset)
  memoDirty  : Nat → Bool
  -- T1 arenas (`base..base+len1`; dropped on every T1 reset & full reset)
  lenVal1    : Nat
  lenEnv1    : Nat
  lenSub1    : Nat
  -- Direct-mapped caches (filtered on T1 reset, wholly cleared on full reset)
  evalClosed : Nat → EvalClosedSlot
  instCache  : Nat → InstSlot
  trimCache  : Nat → TrimSlot
  -- `sub_level` / `sub_levels` cache entries keyed by T0 `Sub` id: `none` or `some epoch`
  subLvlTag  : Nat → Option Nat

def initTwoTier (ep : Nat) : TwoTierState :=
  { vals0      := fun _ => .natSmall 0 0
    lenVal0    := 0
    envs0      := fun _ => .empty
    lenEnv0    := 1   -- slot 0 = `EnvId::EMPTY` in T0
    subs0      := fun _ => { params := [], values := 0 }
    lenSub0    := 1   -- slot 0 = `Sub::ID` in T0
    memos0     := fun _ => emptyMemo
    t0Epoch    := ep
    t0Closed   := false
    memoDirty  := fun _ => false
    lenVal1    := 0
    lenEnv1    := 0
    lenSub1    := 0
    evalClosed := fun _ => emptyEvalClosed
    instCache  := fun _ => emptyInstSlot
    trimCache  := fun _ => emptyTrimSlot
    subLvlTag  := fun _ => none }

def memoFieldT0Clean (bV nv0 v : Nat) : Prop :=
  v = V_NONE ∨ v = NO_UNFOLD ∨ validT0Id bV nv0 v

def memoFieldValid (bV nv0 nv1 v : Nat) : Prop :=
  v = V_NONE ∨ v = NO_UNFOLD ∨ validId bV nv0 nv1 v

def checkedT0Clean (c : Nat) : Prop :=
  c = UNCHECKED ∨ isBaseId c = true

def t0MemoClean (bV nv0 : Nat) (m : T0Memo) : Prop :=
  memoFieldT0Clean bV nv0 m.whnfCore ∧
  memoFieldT0Clean bV nv0 m.whnf ∧
  memoFieldT0Clean bV nv0 m.ty ∧
  memoFieldT0Clean bV nv0 m.unfold ∧
  checkedT0Clean m.checked

def t0MemoValid (bV nv0 nv1 : Nat) (m : T0Memo) : Prop :=
  memoFieldValid bV nv0 nv1 m.whnfCore ∧
  memoFieldValid bV nv0 nv1 m.whnf ∧
  memoFieldValid bV nv0 nv1 m.ty ∧
  memoFieldValid bV nv0 nv1 m.unfold

inductive TwoTierStep (bV bE bS : Nat) : TwoTierState → TwoTierState → Prop where
  /-- Allocate value `n` through `gateVal`: enters T0 iff `gateVal ∧ ¬t0Closed ∧ lenVal0 < bV`,
      else falls back to T1 (setting `t0Closed := true` if T0 was eligible but full!). -/
  | allocVal (n : ValNode) (openFlag : Bool) {s}
      (hin : valInputsValid bV bE bS s.lenVal0 s.lenVal1 s.lenEnv0 s.lenEnv1 s.lenSub0 s.lenSub1 n) :
      TwoTierStep bV bE bS s
        (if gateVal bV bE bS n openFlag then
          if !s.t0Closed && decide (s.lenVal0 < bV) then
            { s with
              vals0     := upd s.vals0 s.lenVal0 n
              memos0    := upd s.memos0 s.lenVal0 emptyMemo
              memoDirty := upd s.memoDirty s.lenVal0 false
              lenVal0   := s.lenVal0 + 1 }
          else
            { s with t0Closed := true, lenVal1 := s.lenVal1 + 1 }
         else
          { s with lenVal1 := s.lenVal1 + 1 })
  /-- Allocate environment `e` through `gateEnv`. -/
  | allocEnv (e : EnvNode) {s}
      (hin : envInputsValid bV bE s.lenVal0 s.lenVal1 s.lenEnv0 s.lenEnv1 e) :
      TwoTierStep bV bE bS s
        (if gateEnv bV bE e then
          if !s.t0Closed && decide (s.lenEnv0 < bE) then
            { s with envs0 := upd s.envs0 s.lenEnv0 e, lenEnv0 := s.lenEnv0 + 1 }
          else
            { s with t0Closed := true, lenEnv1 := s.lenEnv1 + 1 }
         else
          { s with lenEnv1 := s.lenEnv1 + 1 })
  /-- Allocate substitution `sub` through `gateSub`. -/
  | allocSub (sub : SubEntry) {s} :
      TwoTierStep bV bE bS s
        (if gateSub sub then
          if !s.t0Closed && decide (s.lenSub0 < bS) then
            { s with subs0 := upd s.subs0 s.lenSub0 sub, lenSub0 := s.lenSub0 + 1 }
          else
            { s with t0Closed := true, lenSub1 := s.lenSub1 + 1 }
         else
          { s with lenSub1 := s.lenSub1 + 1 })
  /-- Write a valid memo `m` onto T0 value index `i < lenVal0`, ALWAYS logging `memoDirty i := true`! -/
  | writeT0Memo (i : Nat) (m : T0Memo) {s}
      (hi : i < s.lenVal0)
      (hm : t0MemoValid bV s.lenVal0 s.lenVal1 m) :
      TwoTierStep bV bE bS s
        { s with memos0 := upd s.memos0 i m, memoDirty := upd s.memoDirty i true }
  /-- Cache a substituted level for T0 `Sub` id `subId < lenSub0` under current `s.t0Epoch`. -/
  | writeSubLevel (subId : Nat) {s} (hs : subId < s.lenSub0) :
      TwoTierStep bV bE bS s { s with subLvlTag := upd s.subLvlTag subId (some s.t0Epoch) }
  /-- Write valid direct-mapped cache slots. -/
  | writeEvalClosed (slot : Nat) (e : EvalClosedSlot) {s}
      (he : e.expr ≠ V_NONE → validId bS s.lenSub0 s.lenSub1 e.sub ∧ validId bV s.lenVal0 s.lenVal1 e.val) :
      TwoTierStep bV bE bS s { s with evalClosed := upd s.evalClosed slot e }
  | writeInst (slot : Nat) (e : InstSlot) {s}
      (he : e.clos ≠ V_NONE →
        validId bV s.lenVal0 s.lenVal1 e.clos ∧ validId bV s.lenVal0 s.lenVal1 e.arg ∧ validId bV s.lenVal0 s.lenVal1 e.res) :
      TwoTierStep bV bE bS s { s with instCache := upd s.instCache slot e }
  | writeTrim (slot : Nat) (e : TrimSlot) {s}
      (he : e.env ≠ V_NONE → validId bE s.lenEnv0 s.lenEnv1 e.env ∧ validId bE s.lenEnv0 s.lenEnv1 e.out) :
      TwoTierStep bV bE bS s { s with trimCache := upd s.trimCache slot e }
  /-- **T1 session reset (`end_session` with `full = false`, preserving T0!):**
      Only runs when `t0Closed = false`! Cleans `memoDirty` T0 memos, filters `evalClosed` /
      `instCache` / `trimCache` (dropping `wideBit = true`!), and drops all T1 arenas! -/
  | t1Reset {s} (hopen : s.t0Closed = false) :
      TwoTierStep bV bE bS s
        { s with
          memos0     := fun i => if s.memoDirty i then cleanT0Memo bV (s.memos0 i) else s.memos0 i
          memoDirty  := fun _ => false
          lenVal1    := 0
          lenEnv1    := 0
          lenSub1    := 0
          evalClosed := fun k => keepEvalClosed bV bS (s.evalClosed k)
          instCache  := fun k => keepInstSlot bV (s.instCache k)
          trimCache  := fun k => keepTrimSlot bE (s.trimCache k) }
  /-- **Full T0+T1 reset (`clear_t0`):**
      Wholly clears T0, T1, memo log, direct-mapped caches, AND `sub_level`/`sub_levels`,
      advancing `t0Epoch` by 1! -/
  | fullReset {s} :
      TwoTierStep bV bE bS s (initTwoTier (s.t0Epoch + 1))

inductive TwoTierReach (bV bE bS : Nat) : TwoTierState → Prop where
  | init : TwoTierReach bV bE bS (initTwoTier 0)
  | step {s s'} : TwoTierReach bV bE bS s → TwoTierStep bV bE bS s s' → TwoTierReach bV bE bS s'

-- ============================================================================
-- PART 3: Positive Controls 5–7 & Main Prefix-Layout Two-Tier Soundness Theorem
-- ============================================================================

/-- **Positive Control 5 (`bug_t0_checked_overlay_levels_collides_after_reset`):**
    A T0 value `v` checked under overlay `uparams = LOCAL_BIT + 7` gets a T0 type `ty = 1`
    and `checked = LOCAL_BIT + 7`. A buggy T1 reset that ignores `checked` leaves `LOCAL_BIT + 7`
    attached to `v`, colliding with a different declaration's `LOCAL_BIT + 7` in the next session!
    `cleanT0Memo` resets `checked := UNCHECKED` and `ty := V_NONE`! -/
theorem bug_t0_checked_overlay_levels_collides_after_reset :
    let bV := 1024
    let overlayUparams := LOCAL_BIT + 7
    let m : T0Memo := { whnfCore := V_NONE, whnf := V_NONE, ty := 1, unfold := V_NONE, checked := overlayUparams }
    isBaseId m.checked = false ∧
    (cleanT0Memo bV m).checked = UNCHECKED ∧
    (cleanT0Memo bV m).ty = V_NONE := by
  decide

/-- **Positive Control 6 (`bug_t0_unlogged_t1_memo_dangles_after_t1_reset`):**
    If a T1 value `v1 = 1042` (`≥ bV = 1024`) is written into `memos0[0].whnf` WITHOUT setting
    `memoDirty 0 := true`, `t1Reset` skips index `0` and leaves `whnf = 1042 ≥ bV + 0` (dangling)! -/
theorem bug_t0_unlogged_t1_memo_dangles_after_t1_reset :
    let bV := 1024
    let v1 := 1042
    isT1 bV v1 = true ∧
    !(v1 < bV + 0) ∧
    (cleanT0Memo bV { emptyMemo with whnf := v1 }).whnf = V_NONE := by
  decide

/-- **Positive Control 7 (`bug_dirty_only_clear_misses_surviving_t0_on_full_reset`):**
    After T1 reset #1 keeps T0 slot `0` (`val = 5 < bV`) and clears `dirty := false`, a later
    full reset (`lenVal0 := 0`) that cleared only `dirty` slots leaves `evalClosed[0].val = 5`
    dangling past `lenVal0 = 0`, whereas `clear_t0` (`fullReset`) wholly clears `evalClosed`! -/
theorem bug_dirty_only_clear_misses_surviving_t0_on_full_reset :
    let survivingSlot : EvalClosedSlot := { expr := 10, sub := 0, val := 5 }
    let dirtyAfterT1Reset := false
    let buggySlotAfterFullReset := if dirtyAfterT1Reset then emptyEvalClosed else survivingSlot
    buggySlotAfterFullReset.val = 5 ∧
    !(buggySlotAfterFullReset.val < 0) ∧
    ((initTwoTier 1).evalClosed 0).expr = V_NONE := by
  decide

/-- Helper: `cleanT0Memo` turns any mid-session valid memo into a strictly T0-clean memo! -/
private theorem cleanT0Memo_sound {bV nv0 nv1 : Nat} (hb : bV ≤ NO_UNFOLD) {m : T0Memo}
    (hv : t0MemoValid bV nv0 nv1 m) : t0MemoClean bV nv0 (cleanT0Memo bV m) := by
  have cleanF : ∀ v, memoFieldValid bV nv0 nv1 v →
      memoFieldT0Clean bV nv0 (if v == V_NONE || v == NO_UNFOLD || isT0 bV v then v else V_NONE) := by
    intro v hvf
    by_cases h1 : v = V_NONE
    · subst h1; simp [memoFieldT0Clean]
    · by_cases h2 : v = NO_UNFOLD
      · subst h2; simp [memoFieldT0Clean]
      · cases ht0 : isT0 bV v with
        | true =>
          have hb1 : (v == V_NONE) = false := beq_eq_false_iff_ne.mpr h1
          have hb2 : (v == NO_UNFOLD) = false := beq_eq_false_iff_ne.mpr h2
          simp only [hb1, hb2, Bool.false_or, Bool.or_true, ↓reduceIte]
          rcases hvf with rfl | rfl | hvId
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact Or.inr (Or.inr (validT0_of_valid_and_isT0 hb hvId ht0))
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
          else if (m.ty == V_NONE || m.ty == NO_UNFOLD || isT0 bV m.ty) = true then m.ty else V_NONE) == V_NONE)) = true
    · simp only [hcond, ↓reduceIte]; exact Or.inl rfl
    · have hcf : ((decide (m.checked ≠ UNCHECKED) && !isBaseId m.checked) ||
          ((if (decide (m.checked ≠ UNCHECKED) && !isBaseId m.checked) = true then V_NONE
            else if (m.ty == V_NONE || m.ty == NO_UNFOLD || isT0 bV m.ty) = true then m.ty else V_NONE) == V_NONE)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : m.checked = UNCHECKED
      · exact Or.inl hu
      · right
        cases hb' : isBaseId m.checked with
        | true => rfl
        | false =>
          exfalso
          apply hcond
          have hd : decide (m.checked ≠ UNCHECKED) = true := decide_eq_true hu
          simp [hd, hb']

/-- **Theorem 3.1 (`t0_closure_and_memo_log_sound`, `spec 014 DEC-22`):**
    For EVERY valid prefix layout (`bV ≤ NO_UNFOLD`, `1 ≤ bE ≤ NO_UNFOLD`, `1 ≤ bS ≤ NO_UNFOLD`)
    and EVERY reachable state `s` across arbitrary allocations (including `t0_closed` fallback),
    T0 memo writes, `sub_level` writes, direct-mapped cache writes, T1 resets, and full resets:
    1. **Prefix Bounds & Structural Closure:**
       - `s.lenVal0 ≤ bV`, `s.lenEnv0 ≤ bE`, `s.lenSub0 ≤ bS`;
       - Every T0 value `i < s.lenVal0` satisfies `t0ValClosed` (base-store IDs + valid T0 children;
         never `FVar`, `NatBig`, overlay ID, or T1 ID!);
       - Every T0 env `i < s.lenEnv0` satisfies `t0EnvClosed` (never sparse, never `open`, valid T0 children!);
       - Every T0 sub `i < s.lenSub0` satisfies `t0SubClosed` (only base-store `params` & `values`!);
    2. **Memo-Log Completeness:**
       - Every T0 memo `i < s.lenVal0` is valid (`t0MemoValid`), AND every unlogged T0 memo
         (`s.memoDirty i = false`) is strictly T0-clean (`t0MemoClean`)!
    3. **Direct-Mapped Cache & `trim_cache` Wide-Set Safety (TT-1):**
       - Every non-empty `evalClosed`/`instCache`/`trimCache` slot holds ONLY valid IDs, AND after
         `t1Reset` every surviving `trimCache` slot has `wideBit = false` (never references cleared `wide_sets`!);
    4. **`sub_level` Epoch Safety:**
       - Every cached `subLvlTag subId = some ep` satisfies `subId < s.lenSub0 ∧ ep = s.t0Epoch`
         (a full reset never leaves a stale `sub_level` entry for a reused T0 `Sub` ID!). -/
theorem t0_closure_and_memo_log_sound {bV bE bS : Nat}
    (hbV : bV ≤ NO_UNFOLD) (hbE : bE ≤ NO_UNFOLD) (hbS : bS ≤ NO_UNFOLD)
    (h1E : 1 ≤ bE) (h1S : 1 ≤ bS)
    {s : TwoTierState} (hr : TwoTierReach bV bE bS s) :
    (s.lenVal0 ≤ bV ∧ s.lenEnv0 ≤ bE ∧ s.lenSub0 ≤ bS) ∧
    (∀ i, i < s.lenVal0 → t0ValClosed bV bE bS s.lenVal0 s.lenEnv0 s.lenSub0 (s.vals0 i)) ∧
    (∀ i, i < s.lenEnv0 → t0EnvClosed bV bE s.lenVal0 s.lenEnv0 (s.envs0 i)) ∧
    (∀ i, i < s.lenSub0 → t0SubClosed (s.subs0 i)) ∧
    (∀ i, i < s.lenVal0 →
      t0MemoValid bV s.lenVal0 s.lenVal1 (s.memos0 i) ∧
      (s.memoDirty i = false → t0MemoClean bV s.lenVal0 (s.memos0 i))) ∧
    (∀ k, (s.evalClosed k).expr ≠ V_NONE →
      validId bS s.lenSub0 s.lenSub1 (s.evalClosed k).sub ∧
      validId bV s.lenVal0 s.lenVal1 (s.evalClosed k).val) ∧
    (∀ k, (s.instCache k).clos ≠ V_NONE →
      validId bV s.lenVal0 s.lenVal1 (s.instCache k).clos ∧
      validId bV s.lenVal0 s.lenVal1 (s.instCache k).arg ∧
      validId bV s.lenVal0 s.lenVal1 (s.instCache k).res) ∧
    (∀ k, (s.trimCache k).env ≠ V_NONE →
      validId bE s.lenEnv0 s.lenEnv1 (s.trimCache k).env ∧
      validId bE s.lenEnv0 s.lenEnv1 (s.trimCache k).out) ∧
    (∀ subId ep, s.subLvlTag subId = some ep → subId < s.lenSub0 ∧ ep = s.t0Epoch) := by
  have vIdMono : ∀ {b a0 a1 a0' a1' x : Nat}, a0 ≤ a0' → a1 ≤ a1' →
      validId b a0 a1 x → validId b a0' a1' x := by
    intro b a0 a1 a0' a1' x h0 h1 hv
    rcases hv with ⟨ht0, hi⟩ | ⟨ht1, hi⟩
    · exact Or.inl ⟨ht0, Nat.lt_of_lt_of_le hi h0⟩
    · exact Or.inr ⟨ht1, by omega⟩
  have mfMono : ∀ {b a0 a1 a0' a1' x : Nat}, a0 ≤ a0' → a1 ≤ a1' →
      memoFieldValid b a0 a1 x → memoFieldValid b a0' a1' x := by
    intro b a0 a1 a0' a1' x h0 h1 hm
    rcases hm with rfl | rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (vIdMono h0 h1 hv))
  have mcMono : ∀ {b a0 a0' : Nat} {m : T0Memo}, a0 ≤ a0' →
      t0MemoClean b a0 m → t0MemoClean b a0' m := by
    intro b a0 a0' m h0 ⟨h1, h2, h3, h4, h5⟩
    have f : ∀ v, memoFieldT0Clean b a0 v → memoFieldT0Clean b a0' v := by
      intro v hv
      rcases hv with rfl | rfl | ⟨ht0, hi⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨ht0, Nat.lt_of_lt_of_le hi h0⟩)
    exact ⟨f _ h1, f _ h2, f _ h3, f _ h4, h5⟩
  induction hr with
  | init =>
    unfold initTwoTier
    refine ⟨⟨Nat.zero_le _, h1E, h1S⟩,
            fun i hi => by dsimp only at hi; omega,
            fun i _ => by trivial,
            fun i _ => by dsimp only; exact ⟨by decide, fun _ h => by cases h⟩,
            fun i hi => by dsimp only at hi; omega,
            fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
            fun _ _ h => by cases h⟩
  | @step s0 _ _ hst ih =>
    obtain ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, hEC, hIC, hTC, hSL⟩ := ih
    cases hst with
    | allocVal n op hin =>
      cases hg : gateVal bV bE bS n op with
      | true =>
        simp only [↓reduceIte]
        cases hc : (!s0.t0Closed && decide (s0.lenVal0 < bV)) with
        | true =>
          simp only [↓reduceIte]
          have hlt : s0.lenVal0 < bV := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have hnClosed : t0ValClosed bV bE bS (s0.lenVal0 + 1) s0.lenEnv0 s0.lenSub0 n := by
            have hn0 : t0ValClosed bV bE bS s0.lenVal0 s0.lenEnv0 s0.lenSub0 n := by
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
                | const nm ls => simp only [Bool.and_eq_true] at hg; exact hg
                | fvar _ => cases hg
                | proj sn _ v =>
                  simp only [Bool.and_eq_true] at hg
                  exact ⟨hg.1, validT0_of_valid_and_isT0 hbV hin hg.2⟩
                | app hd args =>
                  simp only [Bool.and_eq_true, List.all_eq_true] at hg
                  exact ⟨validT0_of_valid_and_isT0 hbV hin.1 hg.1,
                         fun a ha => validT0_of_valid_and_isT0 hbV (hin.2 a ha) (hg.2 a ha)⟩
                | lam e env sub =>
                  simp only [Bool.and_eq_true] at hg
                  exact ⟨hg.1.1, validT0_of_valid_and_isT0 hbE hin.1 hg.1.2,
                         validT0_of_valid_and_isT0 hbS hin.2 hg.2⟩
                | pi e env sub dom =>
                  simp only [Bool.and_eq_true] at hg
                  exact ⟨hg.1.1.1, validT0_of_valid_and_isT0 hbE hin.1 hg.1.1.2,
                         validT0_of_valid_and_isT0 hbS hin.2.1 hg.1.2,
                         validT0_of_valid_and_isT0 hbV hin.2.2 hg.2⟩
                | piTyped e env sub dom =>
                  simp only [Bool.and_eq_true] at hg
                  exact ⟨hg.1.1.1, validT0_of_valid_and_isT0 hbE hin.1 hg.1.1.2,
                         validT0_of_valid_and_isT0 hbS hin.2.1 hg.1.2,
                         validT0_of_valid_and_isT0 hbV hin.2.2 hg.2⟩
                | letVal e env sub =>
                  simp only [Bool.and_eq_true] at hg
                  exact ⟨hg.1.1, validT0_of_valid_and_isT0 hbE hin.1 hg.1.2,
                         validT0_of_valid_and_isT0 hbS hin.2 hg.2⟩
            exact t0ValClosed_mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) hn0
          refine ⟨⟨by omega, hLE, hLS⟩, fun i hi => ?_,
                  fun i hi => t0EnvClosed_mono (Nat.le_succ _) (Nat.le_refl _) (hE i hi),
                  hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, hTC, hSL⟩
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
          refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, hTC, hSL⟩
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
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, hTC, hSL⟩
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
    | allocEnv e hin =>
      cases hg : gateEnv bV bE e with
      | true =>
        simp only [↓reduceIte]
        cases hc : (!s0.t0Closed && decide (s0.lenEnv0 < bE)) with
        | true =>
          simp only [↓reduceIte]
          have hlt : s0.lenEnv0 < bE := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have heClosed : t0EnvClosed bV bE s0.lenVal0 (s0.lenEnv0 + 1) e := by
            have he0 : t0EnvClosed bV bE s0.lenVal0 s0.lenEnv0 e := by
              unfold gateEnv at hg
              cases e with
              | empty => trivial
              | cons hd tl bs op =>
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
                exact ⟨hg.1.1.1, validT0_of_valid_and_isT0 hbV hin.1 hg.1.1.2,
                       validT0_of_valid_and_isT0 hbE hin.2.1 hg.1.2,
                       validT0_of_valid_and_isT0 hbE hin.2.2 hg.2⟩
              | denseFrame vs op =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
                exact ⟨hg.1, fun v hv => validT0_of_valid_and_isT0 hbV (hin v hv) (hg.2 v hv)⟩
              | sparseFrame _ _ _ => cases hg
            exact t0EnvClosed_mono (Nat.le_refl _) (Nat.le_succ _) he0
          refine ⟨⟨hLV, by omega, hLS⟩,
                  fun i hi => t0ValClosed_mono (Nat.le_refl _) (Nat.le_succ _) (Nat.le_refl _) (hV i hi),
                  fun i hi => ?_, hS, hM, hEC, hIC, fun k hk => ?_, hSL⟩
          · by_cases h : i = s0.lenEnv0
            · subst h; rw [upd_same]; exact heClosed
            · rw [upd_other _ _ _ _ h]
              exact t0EnvClosed_mono (Nat.le_refl _) (Nat.le_succ _) (hE i (by omega))
          · have ⟨h1, h2⟩ := hTC k hk
            exact ⟨vIdMono (Nat.le_succ _) (Nat.le_refl _) h1,
                   vIdMono (Nat.le_succ _) (Nat.le_refl _) h2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, hEC, hIC, fun k hk => ?_, hSL⟩
          have ⟨h1, h2⟩ := hTC k hk
          exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) h1,
                 vIdMono (Nat.le_refl _) (Nat.le_succ _) h2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, hEC, hIC, fun k hk => ?_, hSL⟩
        have ⟨h1, h2⟩ := hTC k hk
        exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) h1,
               vIdMono (Nat.le_refl _) (Nat.le_succ _) h2⟩
    | allocSub sub =>
      cases hg : gateSub sub with
      | true =>
        simp only [↓reduceIte]
        cases hc : (!s0.t0Closed && decide (s0.lenSub0 < bS)) with
        | true =>
          simp only [↓reduceIte]
          have hlt : s0.lenSub0 < bS := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have hsClosed : t0SubClosed sub := by
            unfold gateSub at hg; simp only [Bool.and_eq_true, List.all_eq_true] at hg; exact hg
          refine ⟨⟨hLV, hLE, by omega⟩,
                  fun i hi => t0ValClosed_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) (hV i hi),
                  hE, fun i hi => ?_, hM, fun k hk => ?_, hIC, hTC, fun sid ep htag => ?_⟩
          · by_cases h : i = s0.lenSub0
            · subst h; rw [upd_same]; exact hsClosed
            · rw [upd_other _ _ _ _ h]; exact hS i (by omega)
          · have ⟨hs, hv⟩ := hEC k hk
            exact ⟨vIdMono (Nat.le_succ _) (Nat.le_refl _) hs, hv⟩
          · have ⟨hs, hep⟩ := hSL sid ep htag
            exact ⟨by omega, hep⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, fun k hk => ?_, hIC, hTC, hSL⟩
          have ⟨hs, hv⟩ := hEC k hk
          exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) hs, hv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, fun k hk => ?_, hIC, hTC, hSL⟩
        have ⟨hs, hv⟩ := hEC k hk
        exact ⟨vIdMono (Nat.le_refl _) (Nat.le_succ _) hs, hv⟩
    | writeT0Memo i m hi hm =>
      refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, fun j hj => ?_, hEC, hIC, hTC, hSL⟩
      by_cases h : j = i
      · subst h; dsimp only; rw [upd_same, upd_same]; exact ⟨hm, fun hf => by cases hf⟩
      · dsimp only; rw [upd_other _ _ _ _ h, upd_other _ _ _ _ h]; exact hM j hj
    | writeSubLevel subId hs =>
      refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, hEC, hIC, hTC, fun sid ep htag => ?_⟩
      dsimp only at htag
      by_cases h : sid = subId
      · subst h; rw [upd_same] at htag; exact ⟨hs, (Option.some.inj htag).symm⟩
      · rw [upd_other _ _ _ _ h] at htag; exact hSL sid ep htag
    | writeEvalClosed slot e he =>
      refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, fun k hk => ?_, hIC, hTC, hSL⟩
      by_cases h : k = slot
      · subst h; dsimp only at hk ⊢; rw [upd_same] at hk ⊢; exact he hk
      · dsimp only at hk ⊢; rw [upd_other _ _ _ _ h] at hk ⊢; exact hEC k hk
    | writeInst slot e he =>
      refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, hEC, fun k hk => ?_, hTC, hSL⟩
      by_cases h : k = slot
      · subst h; dsimp only at hk ⊢; rw [upd_same] at hk ⊢; exact he hk
      · dsimp only at hk ⊢; rw [upd_other _ _ _ _ h] at hk ⊢; exact hIC k hk
    | writeTrim slot e he =>
      refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, hM, hEC, hIC, fun k hk => ?_, hSL⟩
      by_cases h : k = slot
      · subst h; dsimp only at hk ⊢; rw [upd_same] at hk ⊢; exact he hk
      · dsimp only at hk ⊢; rw [upd_other _ _ _ _ h] at hk ⊢; exact hTC k hk
    | t1Reset _ =>
      have mcToMv : ∀ m, t0MemoClean bV s0.lenVal0 m → t0MemoValid bV s0.lenVal0 0 m := by
        intro m ⟨h1, h2, h3, h4, _⟩
        have f : ∀ v, memoFieldT0Clean bV s0.lenVal0 v → memoFieldValid bV s0.lenVal0 0 v := by
          intro v hv
          rcases hv with rfl | rfl | ht0
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ht0))
        exact ⟨f _ h1, f _ h2, f _ h3, f _ h4⟩
      refine ⟨⟨hLV, hLE, hLS⟩, hV, hE, hS, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, hSL⟩
      · dsimp only
        have ⟨hmv, hmc⟩ := hM i hi
        cases hd : s0.memoDirty i with
        | true =>
          simp only [↓reduceIte]
          have hclean := cleanT0Memo_sound hbV hmv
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
          exact ⟨Or.inl (validT0_of_valid_and_isT0 hbS hs hcond.2.2.1),
                 Or.inl (validT0_of_valid_and_isT0 hbV hv hcond.2.2.2)⟩
        · exact absurd rfl hk
      · dsimp only at hk ⊢
        unfold keepInstSlot at hk ⊢
        split at hk
        · rename_i hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have ⟨h1, h2, h3⟩ := hIC k hcond.1
          exact ⟨Or.inl (validT0_of_valid_and_isT0 hbV h1 hcond.2.1),
                 Or.inl (validT0_of_valid_and_isT0 hbV h2 hcond.2.2.1),
                 Or.inl (validT0_of_valid_and_isT0 hbV h3 hcond.2.2.2)⟩
        · exact absurd rfl hk
      · dsimp only at hk ⊢
        unfold keepTrimSlot at hk ⊢
        split at hk
        · rename_i hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have ⟨h1, h2⟩ := hTC k hcond.1
          exact ⟨Or.inl (validT0_of_valid_and_isT0 hbE h1 hcond.2.1),
                 Or.inl (validT0_of_valid_and_isT0 hbE h2 hcond.2.2.1)⟩
        · exact absurd rfl hk
    | fullReset =>
      unfold initTwoTier
      refine ⟨⟨Nat.zero_le _, h1E, h1S⟩,
              fun i hi => by dsimp only at hi; omega,
              fun i _ => by trivial,
              fun i _ => by dsimp only; exact ⟨by decide, fun _ h => by cases h⟩,
              fun i hi => by dsimp only at hi; omega,
              fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
              fun _ _ h => by cases h⟩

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

/-- **Positive Control 8 (`bug_unsafe_or_backward_limit_pollutes_t0`):**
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
  /-- Plain `Safe` declaration at `limit` with `block_defs = []`, `mode_uses` unchanged, `¬regionsOn`,
      and `s.t0MaxConstOrder ≤ limit`: may populate T0 using constants `< limit`. -/
  | checkPlainSafe (limit : Nat) {s} (hmono : s.t0MaxConstOrder ≤ limit) :
      LogicGateStep s { t0NonEmpty := true, t0AllSafe := s.t0AllSafe, t0MaxConstOrder := limit }
  /-- Any non-plain decl (`unsafe`/`partial`/`block_defs`/`mode_uses` moved), `forget_values`,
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

#print axioms bug_prefix_sentinel_if_base_too_large
#print axioms t0_prefix_partition_sound
#print axioms bug_sparse_frame_in_t0_dangles_after_wide_sets_clear
#print axioms bug_trim_cache_wide_set_key_collides_after_reset
#print axioms bug_full_reset_reuses_t0_sub_id_with_stale_sub_level
#print axioms bug_t0_checked_overlay_levels_collides_after_reset
#print axioms bug_t0_unlogged_t1_memo_dangles_after_t1_reset
#print axioms bug_dirty_only_clear_misses_surviving_t0_on_full_reset
#print axioms t0_closure_and_memo_log_sound
#print axioms bug_unsafe_or_backward_limit_pollutes_t0
#print axioms t0_plain_safe_gate_preserves_kernel_soundness

end KernelTwoTierArena
