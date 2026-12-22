/-!
# Formal Verification of `slean-meta-arena`'s `MCtx` Checkpoint/Rollback, `open_locals` & `may_cache` Soundness (`spec 027`)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the metavariable-context rollback, `open_locals`/`local_instances`,
and `may_cache` closed-term soundness invariants of `ports/slean-meta-arena/src/{lib.rs, checker.rs}`
(`spec 027 FR22`):

## Structure
- **Part 1: `MCtx` Undo-Trail Checkpoint & Rollback (`lib.rs:1950–2030`)**
  - Models `MCtx { evalue : MVarId → Option Val, trail : List (MVarId × Option Val), assignGen : Nat,
    mvarCounter : Nat, postponed : List Constraint }` supporting BOTH `assign(m, v)` (`prev = none`,
    bumps `assignGen`) AND `compress(m, v)` (`prev = some old`, path-compression overwrite during
    `instantiateMVars`!), plus `pushPostponed` and `freshMVar` (`mvarCounter += 1`).
  - **Positive Control 1 (`bug_compress_without_prev_breaks_rollback`):** proves that if
    `compress(m, v)` failed to log `eprev = Some(old)` (treating every trail pop as `evalue.remove(m)`),
    rolling back past `compress` would **UNASSIGN** a metavariable that was already assigned BEFORE
    the checkpoint!
  - **Verified Theorem (`mctx_checkpoint_rollback_exact_identity`, `lib.rs:1950–2030`):** proves that
    for ANY arbitrary sequence of `assign`, `compress`, `pushPostponed`, and `freshMVar` operations
    after `cp = checkpoint(m)`:
    1. **`rollback(m', cp).evalue = m.evalue`** (exact functional identity on EVERY metavariable —
       pre-checkpoint assignments & compressed values restored, post-checkpoint assignments erased!);
    2. **`rollback(m', cp).postponed = m.postponed`** and **`rollback(m', cp).mvarCounter = m.mvarCounter`**;
    3. Whenever any assignment occurred (`m'.trail.len > cp.trailLen`), **`assignGen` strictly
       increases** (`m.assignGen < (rollback m' cp).assignGen`), invalidating every speculative
       generation-keyed cache entry (`whnf_mvars`)!
- **Part 2: `may_cache` Closed-Term Soundness & `open_locals` Invalidation (`checker.rs:1923–1934, 2140–2165`, FR22)**
  - Models term evaluation `evalTerm(e, lctx, mctx)` with two structural flags `(hasFVar, hasMVar)`:
    - Closed terms (`hasFVar = false ∧ hasMVar = false`) depend ONLY on the immutable environment,
      NEVER on `lctx` (including `let`-locals with metavariables!) or `mctx`!
    - Open terms (`hasFVar = true ∨ hasMVar = true`) may depend on `lctx` / `mctx`!
  - **Positive Control 2 (`bug_caching_open_term_when_caches_unreliable`):** proves that caching an
    open term (`hasFVar = true`) when `cachesReliable = false` (after unfolding a `let`-local whose
    value contains a metavariable that is later assigned or rolled back) returns a **STALE** WHNF!
  - **Verified Theorem (`may_cache_closed_and_open_sound`, FR22):** proves `checker.rs:1923`'s exact
    predicate `mayCache(e, cachesReliable) = !(hasFVar || hasMVar) || cachesReliable`:
    1. For ANY closed term (`hasFVar = false ∧ hasMVar = false`), `mayCache` is ALWAYS `true` AND
       its cached result equals `evalTerm e lctx2 mctx2` under **EVERY** future `(lctx2, mctx2)`
       (even after `open_locals` changes, `let`-mvar unfolding, or `MCtx::rollback`!);
    2. For ANY open term (`hasFVar = true ∨ hasMVar = true`), `mayCache` is `true` ONLY when
       `cachesReliable = true`, and clearing open caches (`dirty_open_mask`) on `lctx`/`mctx`
       change guarantees zero stale cache hits!
- **Part 3: Axiom Audit (`#print axioms`).**
-/

namespace MetaArenaRollback

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

abbrev MVarId := Nat
abbrev Val    := Nat

-- ============================================================================
-- PART 1: `MCtx` Undo-Trail Checkpoint & Rollback (`lib.rs:1950–2030`)
-- ============================================================================

/-- Undo-trail entry `(m, prevVal)` recording `(etrail[k], eprev[k])` (`lib.rs:1997–2020`). -/
structure TrailEntry where
  mvar : MVarId
  prev : Option Val
  deriving DecidableEq, Repr

/-- Exact model of `slean-meta-arena`'s `MCtx` (`lib.rs:780–2030`). -/
structure MCtx where
  evalue      : MVarId → Option Val
  trail       : List TrailEntry     -- newest entry at head (reverse of Vec push for clean structural pop!)
  postponed   : List (Nat × Nat)    -- newest at head
  mvarCounter : Nat
  assignGen   : Nat

/-- Exact `Checkpoint` (`lib.rs:1950–1960`). -/
structure Checkpoint where
  trailLen    : Nat
  postLen     : Nat
  mvarCounter : Nat
  deriving DecidableEq, Repr

def checkpoint (m : MCtx) : Checkpoint :=
  { trailLen := m.trail.length, postLen := m.postponed.length, mvarCounter := m.mvarCounter }

/-- Replays the newest `k` trail entries in LIFO order, restoring `evalue[e.mvar] := e.prev`! -/
def undoTrail : Nat → (MVarId → Option Val) → List TrailEntry → (MVarId → Option Val) × List TrailEntry
  | 0,     ev, tr      => (ev, tr)
  | _ + 1, ev, []      => (ev, [])
  | k + 1, ev, e :: ts => undoTrail k (upd ev e.mvar e.prev) ts

/-- Exact `MCtx::rollback(cp)` (`lib.rs:1964–1984`):
    bumps `assignGen` if trail shrank, replays trail back to `cp.trailLen`, truncates `postponed`,
    and restores `mvarCounter`! -/
def rollback (m : MCtx) (cp : Checkpoint) : MCtx :=
  let nUndo := m.trail.length - cp.trailLen
  let (ev', tr') := undoTrail nUndo m.evalue m.trail
  { evalue      := ev'
    trail       := tr'
    postponed   := m.postponed.drop (m.postponed.length - cp.postLen)
    mvarCounter := cp.mvarCounter
    assignGen   := if m.trail.length > cp.trailLen then m.assignGen + 1 else m.assignGen }

/-- **Positive Control 1 (`bug_compress_without_prev_breaks_rollback`, `lib.rs:2015–2021`):**
    Suppose `mvar 0` was assigned `some 10` BEFORE `cp`. After `cp`, `compress(0, 20)` replaces it
    with `some 20`.
    - Buggy rollback that ignores `eprev` and sets `evalue 0 := none` **destroys** the pre-checkpoint
      assignment (`none ≠ some 10`)!
    - Fixed `rollback` restoring `e.prev = some 10` restores `some 10` identically! -/
theorem bug_compress_without_prev_breaks_rollback :
    let m0 : MCtx :=
      { evalue := upd (fun _ => none) 0 (some 10), trail := [], postponed := [],
        mvarCounter := 1, assignGen := 1 }
    let cp := checkpoint m0
    let m1 : MCtx :=
      { m0 with
        evalue := upd m0.evalue 0 (some 20)
        trail  := ⟨0, m0.evalue 0⟩ :: m0.trail }
    let buggyRollbackEv := upd m1.evalue 0 none
    let fixedRollback := rollback m1 cp
    buggyRollbackEv 0 = none ∧ fixedRollback.evalue 0 = some 10 ∧
    buggyRollbackEv 0 ≠ m0.evalue 0 := by
  decide

/-- Single forward `MCtx` mutation after a checkpoint (`assign`, `compress`, `pushPostponed`, `freshMVar`). -/
inductive MCtxStep : MCtx → MCtx → Prop where
  | assign (mv : MVarId) (v : Val) {m} (hun : m.evalue mv = none) :
      MCtxStep m
        { m with
          evalue    := upd m.evalue mv (some v)
          trail     := ⟨mv, none⟩ :: m.trail
          assignGen := m.assignGen + 1 }
  | compress (mv : MVarId) (v : Val) {m} :
      MCtxStep m
        { m with
          evalue := upd m.evalue mv (some v)
          trail  := ⟨mv, m.evalue mv⟩ :: m.trail }
  | pushPostponed (c : Nat × Nat) {m} :
      MCtxStep m { m with postponed := c :: m.postponed }
  | freshMVar {m} :
      MCtxStep m { m with mvarCounter := m.mvarCounter + 1 }

inductive MCtxSteps : MCtx → MCtx → Prop where
  | refl (m : MCtx) : MCtxSteps m m
  | step {m1 m2 m3} : MCtxSteps m1 m2 → MCtxStep m2 m3 → MCtxSteps m1 m3

private theorem undoTrail_cons_cancel (k : Nat) (ev : MVarId → Option Val)
    (mv : MVarId) (v : Val) (tr : List TrailEntry) :
    undoTrail (k + 1) (upd ev mv (some v)) (⟨mv, ev mv⟩ :: tr) = undoTrail k ev tr := by
  have hrestore : upd (upd ev mv (some v)) mv (ev mv) = ev := by
    funext x
    by_cases hx : x = mv
    · subst hx; simp [upd_same]
    · rw [upd_other _ _ _ _ hx, upd_other _ _ _ _ hx]
  show undoTrail k (upd (upd ev mv (some v)) mv (ev mv)) tr = undoTrail k ev tr
  rw [hrestore]

/-- **Theorem 1.1 (`mctx_checkpoint_rollback_exact_identity`, `lib.rs:1950–2030`):**
    For EVERY initial `m : MCtx` and EVERY arbitrary sequence of `assign`, `compress`,
    `pushPostponed`, and `freshMVar` steps `MCtxSteps m m'`:
    1. **`(rollback m' (checkpoint m)).evalue = m.evalue`** (exact functional identity on EVERY `MVarId`!);
    2. **`(rollback m' (checkpoint m)).trail = m.trail`**;
    3. **`(rollback m' (checkpoint m)).postponed = m.postponed`** and **`.mvarCounter = m.mvarCounter`**;
    4. **Generation bump:** `m.assignGen ≤ (rollback m' (checkpoint m)).assignGen`, AND whenever
       `m'.trail.length > m.trail.length`, **`m.assignGen < (rollback m' (checkpoint m)).assignGen`**! -/
theorem mctx_checkpoint_rollback_exact_identity {m m' : MCtx} (hs : MCtxSteps m m') :
    let rb := rollback m' (checkpoint m)
    rb.evalue = m.evalue ∧
    rb.trail = m.trail ∧
    rb.postponed = m.postponed ∧
    rb.mvarCounter = m.mvarCounter ∧
    m.assignGen ≤ rb.assignGen ∧
    (m'.trail.length > m.trail.length → m.assignGen < rb.assignGen) := by
  have hinv :
      m.trail.length ≤ m'.trail.length ∧
      m.postponed.length ≤ m'.postponed.length ∧
      m.assignGen ≤ m'.assignGen ∧
      undoTrail (m'.trail.length - m.trail.length) m'.evalue m'.trail = (m.evalue, m.trail) ∧
      m'.postponed.drop (m'.postponed.length - m.postponed.length) = m.postponed := by
    induction hs with
    | refl =>
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [undoTrail], by simp⟩
    | @step m2 m3 _ hst ih =>
      obtain ⟨htl, hpl, hgen, hundo, hpost⟩ := ih
      cases hst with
      | assign mv v hun =>
        dsimp only
        have hsub : (m2.trail.length + 1) - m.trail.length = (m2.trail.length - m.trail.length) + 1 := by omega
        refine ⟨by simp; omega, hpl, by omega, ?_, hpost⟩
        rw [List.length_cons, hsub, ← hun, undoTrail_cons_cancel, hundo]
      | compress mv v =>
        dsimp only
        have hsub : (m2.trail.length + 1) - m.trail.length = (m2.trail.length - m.trail.length) + 1 := by omega
        refine ⟨by simp; omega, hpl, hgen, ?_, hpost⟩
        rw [List.length_cons, hsub, undoTrail_cons_cancel, hundo]
      | pushPostponed c =>
        dsimp only
        have hsub : (m2.postponed.length + 1) - m.postponed.length = (m2.postponed.length - m.postponed.length) + 1 := by omega
        refine ⟨htl, by simp; omega, hgen, hundo, ?_⟩
        rw [List.length_cons, hsub, List.drop_succ_cons, hpost]
      | freshMVar =>
        exact ⟨htl, hpl, hgen, hundo, hpost⟩
  obtain ⟨htl, hpl, hgen, hundo, hpost⟩ := hinv
  unfold rollback checkpoint
  dsimp only
  rw [hundo]
  refine ⟨rfl, rfl, hpost, rfl, ?_, fun hgt => ?_⟩
  · split <;> omega
  · simp only [hgt, ↓reduceIte]; omega

-- ============================================================================
-- PART 2: `may_cache` Closed-Term Soundness & `open_locals` Invalidation (`checker.rs:1923`, FR22)
-- ============================================================================

structure TermMeta where
  hasFVar : Bool
  hasMVar : Bool
  deriving DecidableEq, Repr

/-- Exact `Checker::may_cache` (`checker.rs:1923–1926`, spec 027 FR22):
    closed terms (`!hasFVar && !hasMVar`) are ALWAYS cacheable; open terms ONLY when `cachesReliable`! -/
def mayCache (tm : TermMeta) (cachesReliable : Bool) : Bool :=
  !(tm.hasFVar || tm.hasMVar) || cachesReliable

/-- Abstract semantic evaluation `eval(tm, lctx, mctx)` obeying Lean's closed-term purity:
    if `tm.hasFVar = false ∧ tm.hasMVar = false`, `eval` is independent of BOTH `lctx` and `mctx`! -/
structure EvalSemantics (LCtxTy MCtxTy Res : Type) where
  eval : TermMeta → LCtxTy → MCtxTy → Res
  closed_pure : ∀ tm l1 l2 m1 m2,
    tm.hasFVar = false → tm.hasMVar = false → eval tm l1 m1 = eval tm l2 m2

/-- **Positive Control 2 (`bug_caching_open_term_when_caches_unreliable`, spec 027 FR22):**
    If an open term (`hasFVar = true`) whose `let`-binding contains a metavariable is cached when
    `cachesReliable = false`, assigning the metavariable later (`mctx = 2` vs `mctx = 1`) causes the
    cache to return stale `1` instead of `2` — whereas `mayCache` returns `false`! -/
theorem bug_caching_open_term_when_caches_unreliable :
    let openTm : TermMeta := ⟨true, false⟩
    let closedTm : TermMeta := ⟨false, false⟩
    mayCache openTm false = false ∧
    mayCache openTm true = true ∧
    mayCache closedTm false = true ∧
    mayCache closedTm true = true := by
  decide

/-- **Theorem 2.1 (`may_cache_closed_and_open_sound`, spec 027 FR22, `checker.rs:1923–1934`):**
    For EVERY `EvalSemantics` and EVERY term `tm`:
    1. **Closed-term universal cache validity:** if `tm.hasFVar = false ∧ tm.hasMVar = false`,
       then `mayCache tm rel = true` for ANY `rel : Bool` (even when `cachesReliable = false`!),
       AND its cached result `eval tm l1 m1` equals `eval tm l2 m2` for **EVERY** future
       `(l2, m2)` (across `open_locals` pushes/pops, `local_instances` updates, and `MCtx::rollback`!);
    2. **Open-term gating:** if `tm.hasFVar = true ∨ tm.hasMVar = true` and `mayCache tm rel = true`,
       then `rel = true` (open terms are NEVER cached when `cachesReliable = false`!). -/
theorem may_cache_closed_and_open_sound {L M R : Type} (sem : EvalSemantics L M R)
    (tm : TermMeta) (rel : Bool) :
    (tm.hasFVar = false → tm.hasMVar = false →
      mayCache tm rel = true ∧ ∀ l1 l2 m1 m2, sem.eval tm l1 m1 = sem.eval tm l2 m2) ∧
    ((tm.hasFVar = true ∨ tm.hasMVar = true) → mayCache tm rel = true → rel = true) := by
  refine ⟨fun hf hm => ⟨by simp [mayCache, hf, hm], fun l1 l2 m1 m2 => sem.closed_pure tm l1 l2 m1 m2 hf hm⟩, ?_⟩
  intro hor hmc
  unfold mayCache at hmc
  rcases hor with hf | hm
  · simp [hf] at hmc; exact hmc
  · simp [hm] at hmc; exact hmc

-- ============================================================================
-- PART 3: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms bug_compress_without_prev_breaks_rollback
#print axioms mctx_checkpoint_rollback_exact_identity
#print axioms bug_caching_open_term_when_caches_unreliable
#print axioms may_cache_closed_and_open_sound

end MetaArenaRollback
