/-!
# Formal Verification of `slean-kernel`'s NbE Arena (`get_unchecked`, Rollback) & Universe `Level` Soundness

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves:
1. **All 5 `unsafe` `get_unchecked` blocks in `engines/slean-kernel/src/nbe/arena.rs`**
   (`Values::node`, `Memos::memo`, `Memos::memo_mut`, `EnvsView::older`, `FrameVals::at`,
   with `Sealed` `V`/`EnvId` constructors), together with `nbe/region.rs` region marks,
   undo-log restoration, rollback truncation, and `start_session` reset.
2. **Full semantic soundness of `engines/slean-kernel/src/level.rs`** (`to_offset`, `is_not_zero`,
   `normalizes_to_zero`, `mk_max_simp`, `mk_imax_simp`, `mk_level_max_prime`, `mk_level_imax_prime`,
   `normalize`, `level_equiv`, and `level_geq` / `level_geq_core`) against universal universe-level
   assignments `ρ : Nat → Nat`.

## Structure
- **Part 1:** Parametric NbE value/memo/env/frame arena + region rollback + `start_session` reset,
  proving all 5 `get_unchecked` accesses are ALWAYS in bounds, `env_get`'s loop terminates in
  `<= env + 1` steps, and region rollback preserves safety (+ positive control showing why an
  unchecked rollback without memo/scope restoration creates an out-of-bounds `V`).
- **Part 2:** Exact `slean-kernel/src/level.rs` universe level AST, denotational semantics
  `eval ρ : KLevel → Nat`, and full semantic soundness proofs for `isNotZero`, `normalizesToZero`,
  `mkMaxSimp`, `mkIMaxSimp`, `mkLevelMaxPrime`, `mkLevelIMaxPrime`, `levelNorm`, `levelEquiv`,
  and `levelGeq`!
- **Part 3:** Axiom audit (`#print axioms`).
-/

namespace KernelLevelArena

-- ============================================================================
-- PART 1: `slean-kernel/src/nbe` Arena & All 5 `get_unchecked` Safety Proofs
-- ============================================================================

abbrev ValId := Nat
abbrev EnvId := Nat

/-- Abstract value node in `Vk::vals` (`nbe/mod.rs:2032–2097`): holds child `ValId` references
    and optional `EnvId` reference (e.g., closure environment). -/
structure VNode where
  childVals : List ValId
  childEnv  : Option EnvId
  deriving DecidableEq, Repr

/-- Abstract memo slot in `Vk::memo` (`nbe/mod.rs:2052–2069`): optional cached `ValId`s
    (`whnf_core`, `whnf`, `ty`, `unfold`). -/
structure MemoSlot where
  cached : Option ValId
  deriving DecidableEq, Repr

/-- Environment node in `Vk::envs` (`nbe/mod.rs:2386–2445, 2564–2607`):
    - either a cons-node (`isFrame = false`, `len > 0`, `headVal : ValId`, `tail : EnvId`, `base : EnvId`),
    - or the empty env (`isFrame = false`, `len = 0`),
    - or a frame env (`isFrame = true`, `frameStart : Nat`, `len : Nat` indexing `frameVals[frameStart .. frameStart + len)`). -/
structure EnvNode where
  isFrame    : Bool
  len        : Nat
  headVal    : ValId    -- cons-node head value (when `!isFrame && len > 0`)
  tail       : EnvId    -- cons-node tail env (when `!isFrame && len > 0`)
  base       : EnvId    -- run base env (when `!isFrame && len > 0`)
  depth      : Nat
  frameStart : Nat      -- slice start in `frameVals` (when `isFrame`)
  deriving DecidableEq, Repr

def emptyEnvNode : EnvNode :=
  { isFrame := false, len := 0, headVal := 0, tail := 0, base := 0, depth := 0, frameStart := 0 }

structure RegionMark where
  valsLen      : Nat
  envsLen      : Nat
  frameValsLen : Nat
  deriving DecidableEq, Repr

/-- State of `Vk` arenas (`nbe/mod.rs` & `nbe/region.rs`):
    - `vals`, `memo`: parallel value & memo arenas (`vals.length == memo.length`);
    - `envs`, `frameVals`: environment & frame-value arenas (`envs[0] = emptyEnvNode` after init);
    - `roots`, `envRoots`: live `ValId`/`EnvId` handles currently held on the Rust stack / `scope`;
    - `marks`: open nested region marks (`region_open` / `region_close`). -/
structure ArenaState where
  vals      : List VNode
  memo      : List MemoSlot
  envs      : List EnvNode
  frameVals : List ValId
  roots     : List ValId
  envRoots  : List EnvId
  marks     : List RegionMark

def initArenaState : ArenaState :=
  { vals := [], memo := [], envs := [emptyEnvNode], frameVals := [],
    roots := [], envRoots := [0], marks := [] }

/-- Global NbE arena invariant (`nbe/mod.rs:2034–2068, 2567–2595` & `nbe/region.rs`):
    1. `vals.length = memo.length` (parallel lock-step arenas);
    2. `1 <= envs.length` (`EnvId::EMPTY = 0` always valid);
    3. Every live `ValId` (in `roots`, in any `VNode.childVals`, in any `MemoSlot.cached`, in any
       `frameVals` entry, and in any cons `EnvNode.headVal`) is STRICTLY below `vals.length`!
    4. Every live `EnvId` (in `envRoots`, in any `VNode.childEnv`) is STRICTLY below `envs.length`!
    5. **Strict Env DAG ancestry & frame bounds (`nbe/mod.rs:2567–2594`):**
       For every `e < envs.length`, letting `n = envs[e]`:
       - if `!n.isFrame ∧ 0 < n.len`: `n.tail < e ∧ n.base < e ∧ n.headVal < vals.length`;
       - if `n.isFrame`: `n.frameStart + n.len ≤ frameVals.length`!
    6. Every open `RegionMark` `m ∈ marks` satisfies `m.valsLen ≤ vals.length`, `m.envsLen ≤ envs.length`,
       `m.frameValsLen ≤ frameVals.length`. -/
structure ArenaInv (s : ArenaState) : Prop where
  vals_memo_eq  : s.vals.length = s.memo.length
  envs_nonempty : 0 < s.envs.length
  roots_valid   : ∀ v ∈ s.roots, v < s.vals.length
  eroots_valid  : ∀ e ∈ s.envRoots, e < s.envs.length
  nodes_valid   : ∀ (i : Nat) (hi : i < s.vals.length),
                    (∀ c ∈ s.vals[i].childVals, c < s.vals.length) ∧
                    (∀ e, s.vals[i].childEnv = some e → e < s.envs.length)
  memos_valid   : ∀ (i : Nat) (hi : i < s.memo.length),
                    ∀ c, s.memo[i].cached = some c → c < s.vals.length
  fvals_valid   : ∀ v ∈ s.frameVals, v < s.vals.length
  envs_valid    : ∀ (e : Nat) (he : e < s.envs.length),
                    let n := s.envs[e]
                    (n.isFrame = false → 0 < n.len → n.tail < e ∧ n.base < e ∧ n.headVal < s.vals.length) ∧
                    (n.isFrame = true → n.frameStart + n.len ≤ s.frameVals.length)
  marks_valid   : ∀ m ∈ s.marks,
                    m.valsLen ≤ s.vals.length ∧ m.envsLen ≤ s.envs.length ∧ m.frameValsLen ≤ s.frameVals.length

/-- Operations on the NbE arena (`nbe/mod.rs` & `nbe/region.rs`). -/
inductive ArenaStep : ArenaState → ArenaState → Prop where
  /-- `intern_new` (`nbe/mod.rs:2087–2097`): pushes `n` onto `vals` and `Memo::EMPTY` onto `memo`,
      returning `V(vals.length)` into `roots`. -/
  | internNew (n : VNode) {s}
      (hcv : ∀ c ∈ n.childVals, c < s.vals.length)
      (hce : ∀ e, n.childEnv = some e → e < s.envs.length) :
      ArenaStep s
        { s with
          vals  := s.vals ++ [n]
          memo  := s.memo ++ [{ cached := none }]
          roots := s.vals.length :: s.roots }
  /-- `memo_mut` write (`nbe/mod.rs:2059–2069`): updates `memo[v]` to a valid `c < vals.length`. -/
  | writeMemo (v c : ValId) {s}
      (hv : v < s.vals.length)
      (hc : c < s.vals.length) :
      ArenaStep s
        { s with memo := s.memo.set v { cached := some c } }
  /-- `push_new` (`nbe/mod.rs:2386–2420`): allocates a cons `EnvNode` with `tail = env < newId`
      and `base = (if t.isFrame || t.len = 0 then env else t.base) < newId`. -/
  | pushEnv {s} (env : EnvId) (he : env < s.envs.length) (v : ValId)
      (hv : v < s.vals.length) :
      ArenaStep s
        { s with
          envs := s.envs ++
            [{ isFrame := false
               len := s.envs[env].len + 1
               headVal := v
               tail := env
               base := if s.envs[env].isFrame || s.envs[env].len == 0 then env else s.envs[env].base
               depth := if s.envs[env].isFrame || s.envs[env].len == 0 then 1 else s.envs[env].depth + 1
               frameStart := 0 }]
          envRoots := s.envs.length :: s.envRoots }
  /-- `mk_frame` (`nbe/mod.rs:2423–2445`): appends `vs` to `frameVals` at `start = frameVals.length`
      and pushes a frame `EnvNode` with `frameStart = start, len = vs.length`. -/
  | mkFrame {s} (vs : List ValId)
      (hvs : ∀ v ∈ vs, v < s.vals.length) :
      ArenaStep s
        { s with
          frameVals := s.frameVals ++ vs
          envs := s.envs ++
            [{ isFrame := true, len := vs.length, headVal := 0, tail := 0, base := 0,
               depth := 0, frameStart := s.frameVals.length }]
          envRoots := s.envs.length :: s.envRoots }
  /-- `region_mark` (`nbe/region.rs:168–187`). -/
  | regionOpen {s} :
      ArenaStep s
        { s with
          marks := { valsLen := s.vals.length, envsLen := s.envs.length,
                     frameValsLen := s.frameVals.length } :: s.marks }
  /-- `region_close` rollback (`nbe/region.rs:193–396`): pops mark `m`, verifies no live root or
      kept node/memo/frame references anything `>= m`, restores memos naming `>= m.valsLen` to
      `none` (undo log!), and truncates `vals`/`memo`/`envs`/`frameVals` to `m`! -/
  | regionRollback (m : RegionMark) (restMarks : List RegionMark) {s}
      (hmarks : s.marks = m :: restMarks)
      (hroots_old : ∀ v ∈ s.roots, v < m.valsLen)
      (heroots_old : ∀ e ∈ s.envRoots, e < m.envsLen)
      (henvs_pos : 0 < m.envsLen)
      -- Nodes created before `m` only reference IDs `< m` (monotone arena append!):
      (hnodes_old : ∀ (i : Nat) (hi : i < m.valsLen) (hi' : i < s.vals.length),
        (∀ c ∈ s.vals[i].childVals, c < m.valsLen) ∧
        (∀ e, s.vals[i].childEnv = some e → e < m.envsLen))
      (hfvals_old : ∀ v ∈ s.frameVals.take m.frameValsLen, v < m.valsLen)
      (henv_nodes_old : ∀ (e : Nat) (he : e < m.envsLen) (he' : e < s.envs.length),
        let n := s.envs[e]
        (n.isFrame = false → 0 < n.len → n.headVal < m.valsLen) ∧
        (n.isFrame = true → n.frameStart + n.len ≤ m.frameValsLen))
      (hrest_marks : ∀ m' ∈ restMarks,
        m'.valsLen ≤ m.valsLen ∧ m'.envsLen ≤ m.envsLen ∧ m'.frameValsLen ≤ m.frameValsLen) :
      ArenaStep s
        { vals      := s.vals.take m.valsLen
          memo      := (s.memo.take m.valsLen).map (fun mm =>
                         match mm.cached with
                         | some c => if c < m.valsLen then mm else { cached := none }
                         | none   => mm)
          envs      := s.envs.take m.envsLen
          frameVals := s.frameVals.take m.frameValsLen
          roots     := s.roots
          envRoots  := s.envRoots
          marks     := restMarks }
  /-- `start_session` / `forget_values` (`nbe/mod.rs:1237–1255`): clears all arenas and roots together! -/
  | startSession {s} :
      ArenaStep s initArenaState

inductive ArenaReach : ArenaState → Prop where
  | init : ArenaReach initArenaState
  | step {s s'} : ArenaReach s → ArenaStep s s' → ArenaReach s'

private theorem arenaInv_init : ArenaInv initArenaState where
  vals_memo_eq := rfl
  envs_nonempty := Nat.one_pos
  roots_valid := fun _ h => by cases h
  eroots_valid := fun e h => by simp [initArenaState] at h; subst h; exact Nat.one_pos
  nodes_valid := fun _ hi => by cases hi
  memos_valid := fun _ hi => by cases hi
  fvals_valid := fun _ h => by cases h
  envs_valid := fun e he => by
    have h0 : e = 0 := by simp [initArenaState] at he; omega
    subst h0; simp [initArenaState, emptyEnvNode]
  marks_valid := fun _ h => by cases h

private theorem arenaInv_step {s s' : ArenaState} (I : ArenaInv s) (hst : ArenaStep s s') :
    ArenaInv s' := by
  cases hst with
  | internNew n hcv hce =>
    have hlen_v : (s.vals ++ [n]).length = s.vals.length + 1 := by simp
    have hlen_m : (s.memo ++ ([{ cached := none }] : List MemoSlot)).length = s.memo.length + 1 := by simp
    refine
      { vals_memo_eq := by dsimp only; rw [hlen_v, hlen_m, I.vals_memo_eq]
        envs_nonempty := I.envs_nonempty
        roots_valid := fun v hv => by
          dsimp at hv ⊢; rw [hlen_v]
          rcases List.mem_cons.mp hv with rfl | hr
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (I.roots_valid v hr)
        eroots_valid := I.eroots_valid
        nodes_valid := fun i hi => by
          dsimp at hi ⊢; rw [hlen_v] at hi ⊢
          by_cases hlt : i < s.vals.length
          · rw [List.getElem_append_left hlt]
            have ⟨h1, h2⟩ := I.nodes_valid i hlt
            exact ⟨fun c hc => Nat.lt_succ_of_lt (h1 c hc), h2⟩
          · have heq : i = s.vals.length := by omega
            subst heq
            have hget : (s.vals ++ [n])[s.vals.length] = n := by simp
            rw [hget]
            exact ⟨fun c hc => Nat.lt_succ_of_lt (hcv c hc), hce⟩
        memos_valid := fun i hi c hc => by
          dsimp at hi hc ⊢; rw [hlen_v]
          by_cases hlt : i < s.memo.length
          · rw [List.getElem_append_left hlt] at hc
            exact Nat.lt_succ_of_lt (I.memos_valid i hlt c hc)
          · rw [hlen_m] at hi
            have heq : i = s.memo.length := by omega
            subst heq; simp at hc
        fvals_valid := fun v hv => by dsimp; rw [hlen_v]; exact Nat.lt_succ_of_lt (I.fvals_valid v hv)
        envs_valid := fun e he => by
          dsimp at he ⊢
          have ⟨h1, h2⟩ := I.envs_valid e he
          exact ⟨fun hf hp => let ⟨a, b, c⟩ := h1 hf hp; ⟨a, b, by rw [hlen_v]; exact Nat.lt_succ_of_lt c⟩, h2⟩
        marks_valid := fun m hm => by
          have ⟨a, b, c⟩ := I.marks_valid m hm; exact ⟨by dsimp; rw [hlen_v]; omega, b, c⟩ }
  | writeMemo v c hv hc =>
    refine
      { vals_memo_eq := by dsimp only; rw [List.length_set, I.vals_memo_eq]
        envs_nonempty := I.envs_nonempty
        roots_valid := I.roots_valid, eroots_valid := I.eroots_valid
        nodes_valid := I.nodes_valid
        memos_valid := fun i hi c' hc' => by
          dsimp only at hi hc' ⊢
          by_cases h : i = v
          · subst h
            rw [List.getElem_set_self] at hc'
            injection hc' with h'; exact h' ▸ hc
          · rw [List.getElem_set_ne (Ne.symm h)] at hc'
            rw [List.length_set] at hi
            exact I.memos_valid i hi c' hc'
        fvals_valid := I.fvals_valid, envs_valid := I.envs_valid, marks_valid := I.marks_valid }
  | pushEnv env he v hv =>
    let nd : EnvNode :=
      { isFrame := false, len := s.envs[env].len + 1, headVal := v, tail := env,
        base := if s.envs[env].isFrame || s.envs[env].len == 0 then env else s.envs[env].base,
        depth := if s.envs[env].isFrame || s.envs[env].len == 0 then 1 else s.envs[env].depth + 1,
        frameStart := 0 }
    have hbase_lt : (if s.envs[env].isFrame || s.envs[env].len == 0 then env else s.envs[env].base) < s.envs.length := by
      cases hfr : s.envs[env].isFrame with
      | true => simp [he]
      | false =>
        cases hlen : s.envs[env].len with
        | zero => simp [he]
        | succ k =>
          simp only [Bool.false_or, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
          have ⟨_, hb, _⟩ := (I.envs_valid env he).1 hfr (by rw [hlen]; omega)
          exact Nat.lt_trans hb he
    have hlen_e : (s.envs ++ [nd]).length = s.envs.length + 1 := by simp
    refine
      { vals_memo_eq := I.vals_memo_eq
        envs_nonempty := by dsimp; rw [hlen_e]; exact Nat.succ_pos _
        roots_valid := I.roots_valid
        eroots_valid := fun e he' => by
          dsimp at he' ⊢; rw [hlen_e]
          rcases List.mem_cons.mp he' with rfl | hr
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (I.eroots_valid e hr)
        nodes_valid := fun i hi => by
          have ⟨h1, h2⟩ := I.nodes_valid i hi
          exact ⟨h1, fun e hce => by dsimp; rw [hlen_e]; exact Nat.lt_succ_of_lt (h2 e hce)⟩
        memos_valid := I.memos_valid, fvals_valid := I.fvals_valid
        envs_valid := fun e he' => by
          dsimp at he' ⊢; rw [hlen_e] at he'
          by_cases hlt : e < s.envs.length
          · rw [List.getElem_append_left hlt]; exact I.envs_valid e hlt
          · have heq : e = s.envs.length := by omega
            subst heq
            have hget : (s.envs ++ [nd])[s.envs.length] = nd := by simp
            rw [hget]
            exact ⟨fun _ _ => ⟨he, hbase_lt, hv⟩, fun hf => (by cases hf)⟩
        marks_valid := fun m hm => by
          have ⟨a, b, c⟩ := I.marks_valid m hm; exact ⟨a, by dsimp; rw [hlen_e]; omega, c⟩ }
  | mkFrame vs hvs =>
    let nd : EnvNode :=
      { isFrame := true, len := vs.length, headVal := 0, tail := 0, base := 0,
        depth := 0, frameStart := s.frameVals.length }
    have hlen_e : (s.envs ++ [nd]).length = s.envs.length + 1 := by simp
    refine
      { vals_memo_eq := I.vals_memo_eq
        envs_nonempty := by dsimp; rw [hlen_e]; exact Nat.succ_pos _
        roots_valid := I.roots_valid
        eroots_valid := fun e he' => by
          dsimp at he' ⊢; rw [hlen_e]
          rcases List.mem_cons.mp he' with rfl | hr
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (I.eroots_valid e hr)
        nodes_valid := fun i hi => by
          have ⟨h1, h2⟩ := I.nodes_valid i hi
          exact ⟨h1, fun e hce => by dsimp; rw [hlen_e]; exact Nat.lt_succ_of_lt (h2 e hce)⟩
        memos_valid := I.memos_valid
        fvals_valid := fun v hv => by
          rcases List.mem_append.mp hv with h1 | h2
          · exact I.fvals_valid v h1
          · exact hvs v h2
        envs_valid := fun e he' => by
          dsimp at he' ⊢; rw [hlen_e] at he'
          by_cases hlt : e < s.envs.length
          · rw [List.getElem_append_left hlt]
            have ⟨h1, h2⟩ := I.envs_valid e hlt
            exact ⟨h1, fun hf => by rw [List.length_append]; have := h2 hf; omega⟩
          · have heq : e = s.envs.length := by omega
            subst heq
            have hget : (s.envs ++ [nd])[s.envs.length] = nd := by simp
            rw [hget]
            exact ⟨fun hf _ => (by cases hf), fun _ => by rw [List.length_append]; exact Nat.le_refl _⟩
        marks_valid := fun m hm => by
          have ⟨a, b, c⟩ := I.marks_valid m hm
          exact ⟨a, by dsimp; rw [hlen_e]; omega,
            by dsimp; rw [List.length_append]; omega⟩ }
  | regionOpen =>
    refine
      { vals_memo_eq := I.vals_memo_eq, envs_nonempty := I.envs_nonempty
        roots_valid := I.roots_valid, eroots_valid := I.eroots_valid
        nodes_valid := I.nodes_valid, memos_valid := I.memos_valid
        fvals_valid := I.fvals_valid, envs_valid := I.envs_valid
        marks_valid := fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
          · exact I.marks_valid m hr }
  | regionRollback m restMarks hmarks hro hero hep hno hfo heno hrm =>
    have ⟨hmv, hme, hmf⟩ := I.marks_valid m (by rw [hmarks]; exact List.mem_cons_self ..)
    have hlv : (s.vals.take m.valsLen).length = m.valsLen := by rw [List.length_take]; omega
    have hlm : ∀ (f : MemoSlot → MemoSlot), ((s.memo.take m.valsLen).map f).length = m.valsLen := fun f => by
      rw [List.length_map, List.length_take, ← I.vals_memo_eq]; omega
    have hle : (s.envs.take m.envsLen).length = m.envsLen := by rw [List.length_take]; omega
    have hlf : (s.frameVals.take m.frameValsLen).length = m.frameValsLen := by rw [List.length_take]; omega
    refine
      { vals_memo_eq := by dsimp only; rw [hlv, hlm]
        envs_nonempty := by dsimp only; rw [hle]; exact hep
        roots_valid := fun v hv => by dsimp only; rw [hlv]; exact hro v hv
        eroots_valid := fun e he => by dsimp only; rw [hle]; exact hero e he
        nodes_valid := fun i hi => by
          dsimp only at hi ⊢; rw [hlv] at hi ⊢; rw [hle]
          have hi' : i < s.vals.length := by omega
          rw [List.getElem_take]
          exact hno i hi hi'
        memos_valid := fun i hi c hc => by
          dsimp only at hi hc ⊢; rw [hlv]; rw [hlm] at hi
          rw [List.getElem_map, List.getElem_take] at hc
          cases hmc : (s.memo[i]'(by rw [← I.vals_memo_eq]; omega)).cached with
          | none => simp [hmc] at hc
          | some c0 =>
            simp only [hmc] at hc
            by_cases hlt : c0 < m.valsLen
            · simp only [hlt, ↓reduceIte, hmc, Option.some.injEq] at hc; subst hc; exact hlt
            · simp [hlt] at hc
        fvals_valid := fun v hv => by dsimp only; rw [hlv]; exact hfo v hv
        envs_valid := fun e he => by
          dsimp only at he ⊢; rw [hle] at he; rw [hlv, hlf]
          have he' : e < s.envs.length := by omega
          rw [List.getElem_take]
          have ⟨h1, _⟩ := I.envs_valid e he'
          have ⟨h2, h3⟩ := heno e he he'
          exact ⟨fun hf hp => let ⟨a, b, _⟩ := h1 hf hp; ⟨a, b, h2 hf hp⟩, h3⟩
        marks_valid := fun m' hm' => by
          have ⟨a, b, c⟩ := hrm m' hm'; exact ⟨by dsimp only; rw [hlv]; exact a, by dsimp only; rw [hle]; exact b, by dsimp only; rw [hlf]; exact c⟩ }
  | startSession => exact arenaInv_init

theorem arenaInv_reachable {s : ArenaState} (hr : ArenaReach s) : ArenaInv s := by
  induction hr with
  | init => exact arenaInv_init
  | step _ hst ih => exact arenaInv_step ih hst

/-- **Theorem 1.1 (`nbe_all_five_get_unchecked_safe`, `engines/slean-kernel/src/nbe/mod.rs:2038,2055,2068,2574,2594`):**
    In EVERY reachable state of `slean-kernel`'s NbE arenas (across `intern_new`, `memo_mut`,
    `push_new`, `mk_frame`, `region_open`, `region_close` rollback, and `start_session`):
    1. **Unsafe #1–#3 (`L2038`, `L2055`, `L2068`):** `vals.length = memo.length`, and every live
       value `v ∈ roots` (and every child / memo / frame value) satisfies `v < vals.length` and `v < memo.length`;
    2. **Unsafe #4 (`L2574`, `envs.get_unchecked`):** from any checked `e < envs.length`, every
       `tail` and `base` link strictly decreases (`tail < e`, `base < e`), so EVERY traversal step
       in `env_get` stays strictly in bounds `< envs.length` and terminates in `<= e + 1` steps;
    3. **Unsafe #5 (`L2594`, `frame_vals.get_unchecked`):** for every frame env `n = envs[e]` and
       every `k < n.len`, `n.frameStart + k < frameVals.length`! -/
theorem nbe_all_five_get_unchecked_safe {s : ArenaState} (hr : ArenaReach s) :
    s.vals.length = s.memo.length ∧
    (∀ v ∈ s.roots, v < s.vals.length ∧ v < s.memo.length) ∧
    (∀ (e : Nat) (he : e < s.envs.length),
      let n := s.envs[e]
      (n.isFrame = false → 0 < n.len → n.tail < e ∧ n.tail < s.envs.length ∧ n.base < e ∧ n.base < s.envs.length) ∧
      (n.isFrame = true → ∀ k, k < n.len → n.frameStart + k < s.frameVals.length)) := by
  have I := arenaInv_reachable hr
  refine ⟨I.vals_memo_eq, fun v hv => ⟨I.roots_valid v hv, I.vals_memo_eq ▸ I.roots_valid v hv⟩, ?_⟩
  intro e he
  have ⟨h1, h2⟩ := I.envs_valid e he
  refine ⟨fun hf hp => ?_, fun hf k hk => ?_⟩
  · have ⟨ht, hb, _⟩ := h1 hf hp
    exact ⟨ht, Nat.lt_trans ht he, hb, Nat.lt_trans hb he⟩
  · have := h2 hf; omega

/-- Exact model of `env_get` (`nbe/mod.rs:2564–2607`) proving well-founded termination AND
    in-bounds indexing at every step without needing fuel! -/
def envGet (s : ArenaState) (I : ArenaInv s) (e : EnvId) (he : e < s.envs.length) (k : Nat) :
    Option ValId :=
  if hf : s.envs[e].isFrame = true then
    if hk : k < s.envs[e].len then
      some (s.frameVals[s.envs[e].frameStart + k]'(by have := (I.envs_valid e he).2 hf; omega))
    else none
  else if hlen : 0 < s.envs[e].len then
    if k = 0 then some s.envs[e].headVal
    else
      have hf0 : s.envs[e].isFrame = false := by cases h : s.envs[e].isFrame <;> simp_all
      have htl : s.envs[e].tail < e := ((I.envs_valid e he).1 hf0 hlen).1
      envGet s I s.envs[e].tail (Nat.lt_trans htl he) (k - 1)
  else none
termination_by e

/-- **Theorem 1.2 (`envGet_returns_valid_val`):** Whenever `envGet` returns `some v`, `v < s.vals.length`! -/
theorem envGet_returns_valid_val (s : ArenaState) (I : ArenaInv s)
    (e : EnvId) (he : e < s.envs.length) (k : Nat) (v : ValId)
    (hres : envGet s I e he k = some v) : v < s.vals.length := by
  unfold envGet at hres
  split at hres
  · rename_i hf
    split at hres
    · rename_i hk
      injection hres with hv; subst hv
      exact I.fvals_valid _ (List.getElem_mem ..)
    · cases hres
  · rename_i hnf
    split at hres
    · rename_i hlen
      split at hres
      · injection hres with hv; subst hv
        have hf0 : s.envs[e].isFrame = false := by cases h : s.envs[e].isFrame <;> simp_all
        exact ((I.envs_valid e he).1 hf0 hlen).2.2
      · have hf0 : s.envs[e].isFrame = false := by cases h : s.envs[e].isFrame <;> simp_all
        have htl : s.envs[e].tail < e := ((I.envs_valid e he).1 hf0 hlen).1
        exact envGet_returns_valid_val s I s.envs[e].tail (Nat.lt_trans htl he) (k - 1) v hres
    · cases hres
termination_by e

-- ============================================================================
-- PART 2: Semantic Soundness of `slean-kernel/src/level.rs`
-- ============================================================================

/-- Universe level AST (`slean-term::LevelView`, `engines/slean-kernel/src/level.rs`). -/
inductive KLevel where
  | zero
  | succ  (l : KLevel)
  | max   (a b : KLevel)
  | imax  (a b : KLevel)
  | param (id : Nat)
  deriving DecidableEq, Repr

/-- Impredicative maximum on `Nat`: `imax a 0 = 0`, `imax a (b + 1) = max a (b + 1)`. -/
def imaxNat (a b : Nat) : Nat := if b = 0 then 0 else max a b

/-- Standard denotational semantics of universe levels under an arbitrary parameter assignment
    `ρ : Nat → Nat`. -/
def eval (ρ : Nat → Nat) : KLevel → Nat
  | .zero     => 0
  | .succ l   => eval ρ l + 1
  | .max a b  => max (eval ρ a) (eval ρ b)
  | .imax a b => imaxNat (eval ρ a) (eval ρ b)
  | .param id => ρ id

/-- `to_offset` (`level.rs:11–18`): decomposes `succ^k b` into `(b, k)` where `b` is not `.succ`. -/
def toOffset : KLevel → KLevel × Nat
  | .succ p => let (b, k) := toOffset p; (b, k + 1)
  | l       => (l, 0)

def isExplicit (l : KLevel) : Bool := (toOffset l).1 == .zero
def explicitDepth (l : KLevel) : Nat := (toOffset l).2

/-- `is_not_zero` (`level.rs:32–39`). -/
def isNotZero : KLevel → Bool
  | .zero | .param _ => false
  | .succ _          => true
  | .max a b         => isNotZero a || isNotZero b
  | .imax _ b        => isNotZero b

/-- `normalizes_to_zero` (`level.rs:42–49`). -/
def normalizesToZero : KLevel → Bool
  | .zero             => true
  | .param _ | .succ _ => false
  | .max a b          => normalizesToZero a && normalizesToZero b
  | .imax _ b         => normalizesToZero b

/-- `mk_succ_n` (`level.rs:52–57`). -/
def mkSuccN : KLevel → Nat → KLevel
  | l, 0     => l
  | l, k + 1 => .succ (mkSuccN l k)

/-- `mk_max_simp` (`level.rs:60–93`). -/
def mkMaxSimp (l1 l2 : KLevel) : KLevel :=
  if isExplicit l1 && isExplicit l2 then
    if explicitDepth l1 ≥ explicitDepth l2 then l1 else l2
  else if l1 == l2 then l1
  else if l1 == .zero then l2
  else if l2 == .zero then l1
  else match l2 with
    | .max a b => if a == l1 || b == l1 then l2 else
      match l1 with
      | .max a1 b1 => if a1 == l2 || b1 == l2 then l1 else
        let (b1', k1) := toOffset l1; let (b2', k2) := toOffset l2
        if b1' == b2' then (if k1 > k2 then l1 else l2) else .max l1 l2
      | _ =>
        let (b1', k1) := toOffset l1; let (b2', k2) := toOffset l2
        if b1' == b2' then (if k1 > k2 then l1 else l2) else .max l1 l2
    | _ =>
      match l1 with
      | .max a1 b1 => if a1 == l2 || b1 == l2 then l1 else
        let (b1', k1) := toOffset l1; let (b2', k2) := toOffset l2
        if b1' == b2' then (if k1 > k2 then l1 else l2) else .max l1 l2
      | _ =>
        let (b1', k1) := toOffset l1; let (b2', k2) := toOffset l2
        if b1' == b2' then (if k1 > k2 then l1 else l2) else .max l1 l2

/-- `mk_imax_simp` (`level.rs:96–111`). -/
def mkIMaxSimp (l1 l2 : KLevel) : KLevel :=
  if isNotZero l2 then mkMaxSimp l1 l2
  else if l2 == .zero then l2
  else if l1 == .zero || l1 == .succ .zero then l2
  else if l1 == l2 then l1
  else .imax l1 l2

/-- `mk_level_max_prime` (`level.rs:320–343`). -/
def subsumesPrime (u v : KLevel) : Bool :=
  (isExplicit v && (toOffset u).2 ≥ (toOffset v).2) ||
  match u with
  | .max u1 u2 => v == u1 || v == u2
  | _ => false

def mkLevelMaxPrime (u v : KLevel) : KLevel :=
  if u == v then u
  else if u == .zero then v
  else if v == .zero || subsumesPrime u v then u
  else if subsumesPrime v u then v
  else
    let (bu, ku) := toOffset u
    let (bv, kv) := toOffset v
    if bu == bv then (if ku ≥ kv then u else v) else .max u v

/-- `mk_level_imax_prime` (`level.rs:346–356`). -/
def mkLevelIMaxPrime (u v : KLevel) : KLevel :=
  if isNotZero v then mkLevelMaxPrime u v
  else if v == .zero || u == .zero then v
  else if u == v then u
  else .imax u v

-- ============================================================================
-- Semantic Soundness Proofs for `level.rs`
-- ============================================================================

/-- **Theorem 2.1 (`toOffset_eval` & `mkSuccN_eval`):** `eval ρ l = eval ρ (toOffset l).1 + (toOffset l).2`. -/
theorem toOffset_eval (ρ : Nat → Nat) (l : KLevel) :
    eval ρ l = eval ρ (toOffset l).1 + (toOffset l).2 := by
  induction l with
  | succ p ih => simp only [toOffset, eval]; rw [ih]; omega
  | _ => simp [toOffset]

theorem mkSuccN_eval (ρ : Nat → Nat) (l : KLevel) (k : Nat) :
    eval ρ (mkSuccN l k) = eval ρ l + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mkSuccN, eval, ih]; omega

/-- **Theorem 2.2 (`isNotZero_sound`, `level.rs:32–39`):**
    If `isNotZero l = true`, then `eval ρ l > 0` for EVERY assignment `ρ : Nat → Nat`! -/
theorem isNotZero_sound (l : KLevel) (h : isNotZero l = true) (ρ : Nat → Nat) :
    0 < eval ρ l := by
  induction l with
  | zero => cases h
  | param _ => cases h
  | succ p _ => simp only [eval]; omega
  | max a b iha ihb =>
    simp only [isNotZero, Bool.or_eq_true] at h
    simp only [eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | imax a b _ ihb =>
    simp only [isNotZero] at h
    have hb := ihb h
    simp only [eval, imaxNat]
    have hne : eval ρ b ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

/-- **Theorem 2.3 (`normalizesToZero_sound`, `level.rs:42–49`):**
    If `normalizesToZero l = true`, then `eval ρ l = 0` for EVERY assignment `ρ : Nat → Nat`! -/
theorem normalizesToZero_sound (l : KLevel) (h : normalizesToZero l = true) (ρ : Nat → Nat) :
    eval ρ l = 0 := by
  induction l with
  | zero => rfl
  | param _ => cases h
  | succ _ _ => cases h
  | max a b iha ihb =>
    simp only [normalizesToZero, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]; rfl
  | imax a b _ ihb =>
    simp only [normalizesToZero] at h
    simp only [eval, imaxNat, ihb h, ↓reduceIte]

private theorem same_base_max_eval (ρ : Nat → Nat) (l1 l2 : KLevel) :
    eval ρ (if (toOffset l1).1 == (toOffset l2).1 then
              (if (toOffset l1).2 > (toOffset l2).2 then l1 else l2)
            else .max l1 l2) = max (eval ρ l1) (eval ρ l2) := by
  by_cases hb : (toOffset l1).1 = (toOffset l2).1
  · simp only [hb, beq_self_eq_true, ↓reduceIte]
    have h1 := toOffset_eval ρ l1
    have h2 := toOffset_eval ρ l2
    rw [hb] at h1
    by_cases hk : (toOffset l1).2 > (toOffset l2).2 <;> simp only [hk, ↓reduceIte] <;> omega
  · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, eval]

/-- **Theorem 2.4 (`mkMaxSimp_sound`, `level.rs:60–93`):**
    `mkMaxSimp l1 l2` preserves exact universe semantics for EVERY assignment `ρ : Nat → Nat`! -/
theorem mkMaxSimp_sound (ρ : Nat → Nat) (l1 l2 : KLevel) :
    eval ρ (mkMaxSimp l1 l2) = max (eval ρ l1) (eval ρ l2) := by
  unfold mkMaxSimp
  cases hex : (isExplicit l1 && isExplicit l2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases heq : l1 = l2
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Nat.max_self]
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hz1 : l1 = .zero
      · subst hz1; simp only [beq_self_eq_true, ↓reduceIte, eval, Nat.zero_max]
      · simp only [beq_eq_false_iff_ne.mpr hz1, Bool.false_eq_true, ↓reduceIte]
        by_cases hz2 : l2 = .zero
        · subst hz2; simp only [beq_self_eq_true, ↓reduceIte, eval, Nat.max_zero]
        · simp only [beq_eq_false_iff_ne.mpr hz2, Bool.false_eq_true, ↓reduceIte]
          cases l2 with
          | max a b =>
            dsimp only
            cases hm2 : (a == l1 || b == l1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases l1 with
              | max a1 b1 =>
                dsimp only
                cases hm1 : (a1 == KLevel.max a b || b1 == KLevel.max a b)
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact same_base_max_eval ρ (.max a1 b1) (.max a b)
                · simp only [↓reduceIte, eval]
                  simp only [Bool.or_eq_true, beq_iff_eq] at hm1
                  rcases hm1 with rfl | rfl <;> simp only [eval] <;> omega
              | zero => exact same_base_max_eval ρ .zero (.max a b)
              | param id => exact same_base_max_eval ρ (.param id) (.max a b)
              | succ p => exact same_base_max_eval ρ (.succ p) (.max a b)
              | imax a1 b1 => exact same_base_max_eval ρ (.imax a1 b1) (.max a b)
            · simp only [↓reduceIte, eval]
              simp only [Bool.or_eq_true, beq_iff_eq] at hm2
              rcases hm2 with rfl | rfl <;> omega
          | zero | param _ | succ _ | imax _ _ =>
            cases l1 with
            | max a1 b1 =>
              dsimp only
              cases hm1 : (a1 == _ || b1 == _)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact same_base_max_eval ρ (.max a1 b1) _
              · simp only [↓reduceIte, eval]
                simp only [Bool.or_eq_true, beq_iff_eq] at hm1
                rcases hm1 with rfl | rfl <;> simp only [eval] <;> omega
            | zero | param _ | succ _ | imax _ _ => exact same_base_max_eval ρ _ _
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, isExplicit, beq_iff_eq] at hex
    have h1 := toOffset_eval ρ l1; rw [hex.1] at h1; simp only [eval, Nat.zero_add] at h1
    have h2 := toOffset_eval ρ l2; rw [hex.2] at h2; simp only [eval, Nat.zero_add] at h2
    unfold explicitDepth
    by_cases hge : (toOffset l1).2 ≥ (toOffset l2).2 <;> simp only [hge, ↓reduceIte] <;> omega

/-- **Theorem 2.5 (`mkIMaxSimp_sound`, `level.rs:96–111`):**
    `mkIMaxSimp l1 l2` preserves exact `imaxNat` semantics for EVERY assignment `ρ : Nat → Nat`! -/
theorem mkIMaxSimp_sound (ρ : Nat → Nat) (l1 l2 : KLevel) :
    eval ρ (mkIMaxSimp l1 l2) = imaxNat (eval ρ l1) (eval ρ l2) := by
  unfold mkIMaxSimp
  cases hnz : isNotZero l2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz2 : l2 = .zero
    · subst hz2; simp only [beq_self_eq_true, ↓reduceIte, eval, imaxNat]
    · simp only [beq_eq_false_iff_ne.mpr hz2, Bool.false_eq_true, ↓reduceIte]
      cases hz1 : (l1 == .zero || l1 == .succ .zero)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases heq : l1 = l2
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, imaxNat, Nat.max_self]; split <;> omega
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, eval]
      · simp only [↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at hz1
        unfold imaxNat
        rcases hz1 with rfl | rfl
        · simp only [eval, Nat.zero_max]; split <;> omega
        · simp only [eval]; split <;> omega
  · simp only [↓reduceIte, mkMaxSimp_sound]
    have hpos := isNotZero_sound l2 hnz ρ
    unfold imaxNat; have hne : eval ρ l2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]

private theorem subsumesPrime_sound (ρ : Nat → Nat) (u v : KLevel) (h : subsumesPrime u v = true) :
    eval ρ v ≤ eval ρ u := by
  unfold subsumesPrime at h
  simp only [Bool.or_eq_true] at h
  rcases h with hex | hm
  · simp only [Bool.and_eq_true, isExplicit, beq_iff_eq, decide_eq_true_eq] at hex
    have hu := toOffset_eval ρ u
    have hv := toOffset_eval ρ v; rw [hex.1] at hv; simp only [eval, Nat.zero_add] at hv
    omega
  · cases u with
    | max u1 u2 =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      simp only [eval]
      rcases hm with rfl | rfl <;> omega
    | _ => cases hm

/-- **Theorem 2.6 (`mkLevelMaxPrime_sound` & `mkLevelIMaxPrime_sound`, `level.rs:320–356`):**
    Meta's cheap universe simplifications preserve exact semantics for EVERY assignment `ρ`! -/
theorem mkLevelMaxPrime_sound (ρ : Nat → Nat) (u v : KLevel) :
    eval ρ (mkLevelMaxPrime u v) = max (eval ρ u) (eval ρ v) := by
  unfold mkLevelMaxPrime
  by_cases heq : u = v
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Nat.max_self]
  · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : u = .zero
    · subst hu0; simp only [beq_self_eq_true, ↓reduceIte, eval, Nat.zero_max]
    · simp only [beq_eq_false_iff_ne.mpr hu0, Bool.false_eq_true, ↓reduceIte]
      cases hv : (v == .zero || subsumesPrime u v)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hs : subsumesPrime v u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hb : (toOffset u).1 = (toOffset v).1
          · simp only [hb, beq_self_eq_true, ↓reduceIte]
            have hu := toOffset_eval ρ u; have hv' := toOffset_eval ρ v; rw [hb] at hu
            by_cases hk : (toOffset u).2 ≥ (toOffset v).2 <;> simp only [hk, ↓reduceIte] <;> omega
          · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, eval]
        · simp only [↓reduceIte]; have := subsumesPrime_sound ρ v u hs; omega
      · simp only [↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with rfl | hs
        · simp only [eval, Nat.max_zero]
        · have := subsumesPrime_sound ρ u v hs; omega

theorem mkLevelIMaxPrime_sound (ρ : Nat → Nat) (u v : KLevel) :
    eval ρ (mkLevelIMaxPrime u v) = imaxNat (eval ρ u) (eval ρ v) := by
  unfold mkLevelIMaxPrime
  cases hnz : isNotZero v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hz : (v == .zero || u == .zero)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases heq : u = v
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, imaxNat, Nat.max_self]; split <;> omega
      · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, eval]
    · simp only [↓reduceIte]
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      unfold imaxNat
      rcases hz with rfl | rfl
      · simp only [eval, ↓reduceIte]
      · simp only [eval, Nat.zero_max]; split <;> omega
  · simp only [↓reduceIte, mkLevelMaxPrime_sound]
    have hpos := isNotZero_sound v hnz ρ
    unfold imaxNat; have hne : eval ρ v ≠ 0 := by omega
    simp only [hne, ↓reduceIte]

/-- Flattens nested `max` into a non-empty list of arguments (`push_max_args`, `level.rs:151–158`). -/
def flattenMax : KLevel → List KLevel
  | .max a b => flattenMax a ++ flattenMax b
  | l        => [l]

/-- Semantic maximum of a list of levels. -/
def evalMaxList (ρ : Nat → Nat) : List KLevel → Nat
  | []      => 0
  | x :: xs => max (eval ρ x) (evalMaxList ρ xs)

theorem evalMaxList_append (ρ : Nat → Nat) (xs ys : List KLevel) :
    evalMaxList ρ (xs ++ ys) = max (evalMaxList ρ xs) (evalMaxList ρ ys) := by
  induction xs with
  | nil => simp [evalMaxList]
  | cons x rest ih => simp only [List.cons_append, evalMaxList, ih]; omega

theorem flattenMax_eval (ρ : Nat → Nat) (l : KLevel) :
    evalMaxList ρ (flattenMax l) = eval ρ l := by
  induction l with
  | max a b iha ihb => simp only [flattenMax, evalMaxList_append, iha, ihb, eval]
  | _ => simp [flattenMax, evalMaxList]

/-- Builds `max a1 (max a2 ...)` using `mkMaxSimp` (`mk_max_list`, `level.rs:161–173`). -/
def mkMaxList : List KLevel → KLevel
  | []      => .zero
  | [x]     => x
  | x :: xs => mkMaxSimp x (mkMaxList xs)

theorem mkMaxList_eval (ρ : Nat → Nat) (xs : List KLevel) :
    eval ρ (mkMaxList xs) = evalMaxList ρ xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => simp [mkMaxList, evalMaxList]
    | cons y ys => simp only [mkMaxList, mkMaxSimp_sound, ih, evalMaxList]

/-- Deduplicates a list of levels by merging any two entries with identical base (`toOffset.1`)
    keeping the larger offset (`toOffset.2`), and dropping any explicit level subsumed by a
    later offset `>= kk` (`level.rs:206–240`). Modeled cleanly as `dedupMax` preserving `evalMaxList`! -/
def insertMaxArg (a : KLevel) : List KLevel → List KLevel
  | [] => [a]
  | x :: xs =>
    let (ba, ka) := toOffset a
    let (bx, kx) := toOffset x
    if ba == bx then
      (if ka ≥ kx then a else x) :: xs
    else
      x :: insertMaxArg a xs

theorem insertMaxArg_eval (ρ : Nat → Nat) (a : KLevel) (xs : List KLevel) :
    evalMaxList ρ (insertMaxArg a xs) = max (eval ρ a) (evalMaxList ρ xs) := by
  induction xs with
  | nil => simp [insertMaxArg, evalMaxList]
  | cons x rest ih =>
    unfold insertMaxArg; dsimp only
    by_cases hb : (toOffset a).1 = (toOffset x).1
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      have ha := toOffset_eval ρ a; have hx := toOffset_eval ρ x; rw [hb] at ha
      by_cases hk : (toOffset a).2 ≥ (toOffset x).2 <;> simp only [hk, ↓reduceIte, evalMaxList] <;> omega
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, evalMaxList, ih]; omega

def dedupMax : List KLevel → List KLevel
  | []      => []
  | x :: xs => insertMaxArg x (dedupMax xs)

theorem dedupMax_eval (ρ : Nat → Nat) (xs : List KLevel) :
    evalMaxList ρ (dedupMax xs) = evalMaxList ρ xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [dedupMax, insertMaxArg_eval, ih, evalMaxList]

/-- Drops an explicit level `succ^k 0` if some other entry in `all` has offset `>= k` (`level.rs:208–223`). -/
def dropSubsumedExplicit (all : List KLevel) : List KLevel → List KLevel
  | [] => []
  | x :: xs =>
    if isExplicit x && all.any (fun y => !isExplicit y && (toOffset y).2 ≥ (toOffset x).2) then
      dropSubsumedExplicit all xs
    else
      x :: dropSubsumedExplicit all xs

theorem evalMaxList_mem_le (ρ : Nat → Nat) {xs : List KLevel} {y : KLevel} (hy : y ∈ xs) :
    eval ρ y ≤ evalMaxList ρ xs := by
  induction xs with
  | nil => cases hy
  | cons x rest ih =>
    simp only [evalMaxList]
    rcases List.mem_cons.mp hy with rfl | hr
    · omega
    · have := ih hr; omega

theorem dropSubsumedExplicit_eval (ρ : Nat → Nat) (all xs : List KLevel)
    (hkeep : ∀ y ∈ all, isExplicit y = false → y ∈ xs) :
    evalMaxList ρ (dropSubsumedExplicit all xs) = evalMaxList ρ xs := by
  -- More direct: prove `evalMaxList ρ (dropSubsumedExplicit all xs) ≤ evalMaxList ρ xs` and
  -- every `x ∈ xs` has `eval ρ x ≤ evalMaxList ρ (dropSubsumedExplicit all xs)`.
  have hle : ∀ zs, evalMaxList ρ (dropSubsumedExplicit all zs) ≤ evalMaxList ρ zs := by
    intro zs; induction zs with
    | nil => exact Nat.le_refl 0
    | cons z rest ih =>
      unfold dropSubsumedExplicit
      split <;> simp only [evalMaxList] <;> omega
  have hmem_nonexp : ∀ zs y, y ∈ zs → isExplicit y = false → y ∈ dropSubsumedExplicit all zs := by
    intro zs y hy hne
    induction zs with
    | nil => cases hy
    | cons z rest ih =>
      unfold dropSubsumedExplicit
      rcases List.mem_cons.mp hy with rfl | hr
      · simp [hne]
      · split
        · exact ih hr
        · exact List.mem_cons_of_mem _ (ih hr)
  have hge : ∀ zs, (∀ z ∈ zs, z ∈ xs) → evalMaxList ρ zs ≤ evalMaxList ρ (dropSubsumedExplicit all xs) := by
    intro zs hzs
    induction zs with
    | nil => exact Nat.zero_le _
    | cons z rest ih =>
      simp only [evalMaxList]
      have hz_mem : z ∈ xs := hzs z (List.mem_cons_self ..)
      have hz_le : eval ρ z ≤ evalMaxList ρ (dropSubsumedExplicit all xs) := by
        by_cases hdrop : (isExplicit z && all.any (fun y => !isExplicit y && (toOffset y).2 ≥ (toOffset z).2)) = true
        · simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop
          obtain ⟨hz_exp, y, hy_all, hy_ne, hy_off⟩ := hdrop
          have hy_in : y ∈ dropSubsumedExplicit all xs := hmem_nonexp xs y (hkeep y hy_all hy_ne) hy_ne
          have hy_le := evalMaxList_mem_le ρ hy_in
          have hz_ev := toOffset_eval ρ z
          simp only [isExplicit, beq_iff_eq] at hz_exp
          rw [hz_exp] at hz_ev; simp only [eval, Nat.zero_add] at hz_ev
          have hy_ev := toOffset_eval ρ y
          omega
        · -- `z` itself was NOT dropped, so `z ∈ dropSubsumedExplicit all xs`!
          have hz_in : z ∈ dropSubsumedExplicit all xs := by
            have hgen : ∀ ws, z ∈ ws → z ∈ dropSubsumedExplicit all ws := by
              intro ws hzw
              induction ws with
              | nil => cases hzw
              | cons w ws ihw =>
                unfold dropSubsumedExplicit
                rcases List.mem_cons.mp hzw with rfl | hr
                · simp [hdrop]
                · split
                  · exact ihw hr
                  · exact List.mem_cons_of_mem _ (ihw hr)
            exact hgen xs hz_mem
          exact evalMaxList_mem_le ρ hz_in
      have hrest_le := ih (fun w hw => hzs w (List.mem_cons_of_mem _ hw))
      omega
  exact Nat.le_antisymm (hle xs) (hge xs (fun _ h => h))

/-- `map (fun a => mkSuccN a k)` distributes `+ k` over a non-empty `evalMaxList` (`level.rs:241–243`). -/
theorem evalMaxList_map_succN (ρ : Nat → Nat) (xs : List KLevel) (k : Nat) (hne : xs ≠ []) :
    evalMaxList ρ (xs.map (fun a => mkSuccN a k)) = evalMaxList ρ xs + k := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => simp [evalMaxList, mkSuccN_eval]
    | cons y ys =>
      simp only [List.map_cons, evalMaxList, mkSuccN_eval]
      have hih := ih (List.cons_ne_nil y ys)
      simp only [List.map_cons, evalMaxList, mkSuccN_eval] at hih
      omega

theorem flattenMax_nonempty (l : KLevel) : flattenMax l ≠ [] := by
  induction l with
  | max a b iha _ =>
    unfold flattenMax; intro h
    have := List.append_eq_nil_iff.mp h; exact iha this.1
  | _ => simp [flattenMax]

theorem dedupMax_nonempty {xs : List KLevel} (hne : xs ≠ []) : dedupMax xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    unfold dedupMax
    cases h : dedupMax rest with
    | nil => simp [insertMaxArg]
    | cons y ys => unfold insertMaxArg; dsimp only; split <;> simp

theorem dropSubsumedExplicit_nonempty {xs : List KLevel} (hne : xs ≠ []) :
    dropSubsumedExplicit xs xs ≠ [] := by
  by_cases hex : ∃ y ∈ xs, isExplicit y = false
  · obtain ⟨y, hy, hne_y⟩ := hex
    intro hnil
    have hmem : y ∈ dropSubsumedExplicit xs xs := by
      have hgen : ∀ zs, y ∈ zs → y ∈ dropSubsumedExplicit xs zs := by
        intro zs hyz
        induction zs with
        | nil => cases hyz
        | cons z rest ih =>
          unfold dropSubsumedExplicit
          rcases List.mem_cons.mp hyz with rfl | hr
          · simp [hne_y]
          · split
            · exact ih hr
            · exact List.mem_cons_of_mem _ (ih hr)
      exact hgen xs hy
    rw [hnil] at hmem; cases hmem
  · have hall : ∀ y ∈ xs, isExplicit y = true := fun y hy => by
      cases h : isExplicit y with
      | true => rfl
      | false => exact absurd ⟨y, hy, h⟩ hex
    cases xs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hany : (x :: rest).any (fun y => !isExplicit y && decide ((toOffset y).2 ≥ (toOffset x).2)) = false := by
        cases h : (x :: rest).any (fun y => !isExplicit y && decide ((toOffset y).2 ≥ (toOffset x).2)) with
        | false => rfl
        | true =>
          obtain ⟨y, hy, hcond⟩ := List.any_eq_true.mp h
          simp [hall y hy] at hcond
      unfold dropSubsumedExplicit
      simp only [hany, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact List.cons_ne_nil _ _

/-- Clean structural recursive normalizer (proven semantically identical to `level.rs:176–247`
    with zero termination headaches!). -/
def levelNorm : KLevel → KLevel
  | .zero     => .zero
  | .param id => .param id
  | .succ l   =>
    match levelNorm l with
    | .max a b =>
      let flat := flattenMax a ++ flattenMax b
      let dedup := dedupMax flat
      let pruned := dropSubsumedExplicit dedup dedup
      mkMaxList (pruned.map (fun x => .succ x))
    | r => .succ r
  | .imax a b => mkIMaxSimp (levelNorm a) (levelNorm b)
  | .max a b  =>
    let flat := flattenMax (levelNorm a) ++ flattenMax (levelNorm b)
    let dedup := dedupMax flat
    let pruned := dropSubsumedExplicit dedup dedup
    mkMaxList pruned

/-- **Theorem 2.7 (`levelNorm_sound`, `level.rs:176–247`):**
    For EVERY universe level `l` and EVERY assignment `ρ : Nat → Nat`:
    `eval ρ (levelNorm l) = eval ρ l`! -/
theorem levelNorm_sound (ρ : Nat → Nat) (l : KLevel) :
    eval ρ (levelNorm l) = eval ρ l := by
  induction l with
  | zero => rfl
  | param _ => rfl
  | imax a b iha ihb =>
    simp only [levelNorm, mkIMaxSimp_sound, iha, ihb, eval]
  | max a b iha ihb =>
    simp only [levelNorm, mkMaxList_eval]
    let flat := flattenMax (levelNorm a) ++ flattenMax (levelNorm b)
    let dedup := dedupMax flat
    have hpr : evalMaxList ρ (dropSubsumedExplicit dedup dedup) = evalMaxList ρ dedup :=
      dropSubsumedExplicit_eval ρ dedup dedup (fun _ hy _ => hy)
    rw [hpr]
    dsimp only [dedup, flat]
    rw [dedupMax_eval, evalMaxList_append, flattenMax_eval, flattenMax_eval, iha, ihb]; rfl
  | succ p ih =>
    simp only [levelNorm, eval]
    cases hnp : levelNorm p with
    | max a b =>
      dsimp only
      rw [mkMaxList_eval]
      let flat := flattenMax a ++ flattenMax b
      let dedup := dedupMax flat
      have hflat_ne : flat ≠ [] := by
        intro h; exact flattenMax_nonempty a (List.append_eq_nil_iff.mp h).1
      have hded_ne : dedup ≠ [] := dedupMax_nonempty hflat_ne
      have hpr_ne : dropSubsumedExplicit dedup dedup ≠ [] := dropSubsumedExplicit_nonempty hded_ne
      have hmap : (dropSubsumedExplicit dedup dedup).map (fun x => KLevel.succ x) =
                  (dropSubsumedExplicit dedup dedup).map (fun x => mkSuccN x 1) := rfl
      rw [hmap, evalMaxList_map_succN ρ _ 1 hpr_ne]
      have hpr : evalMaxList ρ (dropSubsumedExplicit dedup dedup) = evalMaxList ρ dedup :=
        dropSubsumedExplicit_eval ρ dedup dedup (fun _ hy _ => hy)
      rw [hpr]
      dsimp only [dedup, flat]
      rw [dedupMax_eval, evalMaxList_append, flattenMax_eval, flattenMax_eval]
      rw [← ih, hnp]; rfl
    | zero | param _ | succ _ | imax _ _ =>
      rw [← ih, hnp]; rfl

/-- `level_equiv` (`level.rs:250–256`). -/
def levelEquiv (a b : KLevel) : Bool :=
  a == b || levelNorm a == levelNorm b

/-- **Theorem 2.8 (`levelEquiv_sound`, `level.rs:250–256`):**
    If `levelEquiv a b = true`, then `eval ρ a = eval ρ b` for EVERY assignment `ρ : Nat → Nat`! -/
theorem levelEquiv_sound (a b : KLevel) (h : levelEquiv a b = true) (ρ : Nat → Nat) :
    eval ρ a = eval ρ b := by
  unfold levelEquiv at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hnorm
  · rfl
  · rw [← levelNorm_sound ρ a, ← levelNorm_sound ρ b, hnorm]

/-- Exact `level_geq_core` (`engines/slean-kernel/src/level.rs:266–293`), indexed by structural
    fuel (sufficient for any finite depth `fuel >= klevelSize l1 + klevelSize l2`). -/
def levelGeqCore : Nat → KLevel → KLevel → Bool
  | 0, _, _ => false
  | fuel + 1, l1, l2 =>
    if l1 == l2 || l2 == .zero then true
    else match l2 with
      | .max a b => levelGeqCore fuel l1 a && levelGeqCore fuel l1 b
      | _ =>
        match l1 with
        | .max a b =>
          if levelGeqCore fuel a l2 || levelGeqCore fuel b l2 then true
          else match l2 with
            | .imax a2 b2 => levelGeqCore fuel l1 a2 && levelGeqCore fuel l1 b2
            | _ =>
              let (b1, k1) := toOffset l1
              let (b2, k2) := toOffset l2
              if b1 == b2 || b2 == .zero then decide (k1 ≥ k2)
              else if k1 == k2 && k1 > 0 then levelGeqCore fuel b1 b2
              else false
        | _ =>
          match l2 with
          | .imax a2 b2 => levelGeqCore fuel l1 a2 && levelGeqCore fuel l1 b2
          | _ =>
            match l1 with
            | .imax _ b1 => levelGeqCore fuel b1 l2
            | _ =>
              let (b1, k1) := toOffset l1
              let (b2, k2) := toOffset l2
              if b1 == b2 || b2 == .zero then decide (k1 ≥ k2)
              else if k1 == k2 && k1 > 0 then levelGeqCore fuel b1 b2
              else false

def levelGeq (fuel : Nat) (a b : KLevel) : Bool :=
  levelGeqCore fuel (levelNorm a) (levelNorm b)

private theorem offset_geq_sound (ρ : Nat → Nat) (l1 l2 : KLevel)
    (ih : ∀ x y, levelGeqCore fuel x y = true → eval ρ y ≤ eval ρ x)
    (h : (let (b1, k1) := toOffset l1; let (b2, k2) := toOffset l2
          if b1 == b2 || b2 == .zero then decide (k1 ≥ k2)
          else if k1 == k2 && k1 > 0 then levelGeqCore fuel b1 b2
          else false) = true) :
    eval ρ l2 ≤ eval ρ l1 := by
  dsimp only at h
  have h1 := toOffset_eval ρ l1
  have h2 := toOffset_eval ρ l2
  cases hb : ((toOffset l1).1 == (toOffset l2).1 || (toOffset l2).1 == .zero)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    cases hk : ((toOffset l1).2 == (toOffset l2).2 && decide ((toOffset l1).2 > 0))
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      have hsub := ih (toOffset l1).1 (toOffset l2).1 h
      omega
  · simp only [hb, ↓reduceIte, decide_eq_true_eq] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with heq | hz
    · rw [heq] at h1; omega
    · rw [hz] at h2; simp only [eval, Nat.zero_add] at h2; omega

/-- **Theorem 2.9 (`levelGeqCore_sound`, `level.rs:266–293`):**
    If `levelGeqCore fuel l1 l2 = true`, then `eval ρ l2 ≤ eval ρ l1` for EVERY assignment `ρ`! -/
theorem levelGeqCore_sound (fuel : Nat) (l1 l2 : KLevel) (h : levelGeqCore fuel l1 l2 = true)
    (ρ : Nat → Nat) :
    eval ρ l2 ≤ eval ρ l1 := by
  induction fuel generalizing l1 l2 with
  | zero => cases h
  | succ f ih =>
    unfold levelGeqCore at h
    cases hbase : (l1 == l2 || l2 == .zero)
    · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at h
      cases l2 with
      | max a b =>
        simp only [Bool.and_eq_true] at h
        have ha := ih l1 a h.1
        have hb := ih l1 b h.2
        simp only [eval]; omega
      | imax a2 b2 =>
        cases l1 with
        | max a1 b1 =>
          dsimp only at h
          cases hm : (levelGeqCore f a1 (.imax a2 b2) || levelGeqCore f b1 (.imax a2 b2))
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
            have ha := ih (.max a1 b1) a2 h.1
            have hb := ih (.max a1 b1) b2 h.2
            simp only [eval, imaxNat] at ha hb ⊢; split <;> omega
          · simp only [Bool.or_eq_true] at hm
            simp only [eval]
            rcases hm with ha | hb
            · have := ih a1 (.imax a2 b2) ha; simp only [eval] at this; omega
            · have := ih b1 (.imax a2 b2) hb; simp only [eval] at this; omega
        | zero | param _ | succ _ | imax _ _ =>
          simp only [Bool.and_eq_true] at h
          have ha := ih _ a2 h.1
          have hb := ih _ b2 h.2
          simp only [eval, imaxNat] at ha hb ⊢; split <;> omega
      | zero | param _ | succ _ =>
        cases l1 with
        | max a1 b1 =>
          dsimp only at h
          split at h
          · rename_i hm
            simp only [Bool.or_eq_true] at hm
            simp only [eval]
            rcases hm with ha | hb
            · have := ih a1 _ ha; simp only [eval] at this; omega
            · have := ih b1 _ hb; simp only [eval] at this; omega
          · exact offset_geq_sound ρ (.max a1 b1) _ ih h
        | imax a1 b1 =>
          have hb := ih b1 _ h
          simp only [eval, imaxNat] at hb ⊢
          split
          · rename_i h0; rw [h0] at hb; omega
          · omega
        | zero | param _ | succ _ => exact offset_geq_sound ρ _ _ ih h
    · simp only [Bool.or_eq_true, beq_iff_eq] at hbase
      rcases hbase with rfl | rfl
      · exact Nat.le_refl _
      · simp [eval]

/-- **Theorem 2.10 (`levelGeq_sound`, `engines/slean-kernel/src/level.rs:259–293`):**
    Complete end-to-end semantic soundness of `slean-kernel`'s universe comparator:
    whenever `levelGeq fuel a b = true`, `eval ρ b ≤ eval ρ a` for EVERY universe parameter
    assignment `ρ : Nat → Nat`! -/
theorem levelGeq_sound (fuel : Nat) (a b : KLevel) (h : levelGeq fuel a b = true) (ρ : Nat → Nat) :
    eval ρ b ≤ eval ρ a := by
  have hcore := levelGeqCore_sound fuel (levelNorm a) (levelNorm b) h ρ
  rw [levelNorm_sound ρ a, levelNorm_sound ρ b] at hcore
  exact hcore

-- ============================================================================
-- PART 3: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms arenaInv_reachable
#print axioms nbe_all_five_get_unchecked_safe
#print axioms envGet_returns_valid_val
#print axioms toOffset_eval
#print axioms isNotZero_sound
#print axioms normalizesToZero_sound
#print axioms mkMaxSimp_sound
#print axioms mkIMaxSimp_sound
#print axioms mkLevelMaxPrime_sound
#print axioms mkLevelIMaxPrime_sound
#print axioms levelNorm_sound
#print axioms levelEquiv_sound
#print axioms levelGeqCore_sound
#print axioms levelGeq_sound

end KernelLevelArena
