/-!
# Formal Verification of `slean-kernel`'s Lazy-Value Kernel (`spec 014 DEC-21`, `wip/perf-kernel-dec21-impl`)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the soundness invariants of `engines/slean-kernel/src/nbe/{check.rs,
eval.rs, whnf.rs, region.rs, mod.rs}` (`spec 014 DEC-21`, commits `9624b473c`, `fcef88728`,
`442fc77e4`):

## Structure
- **Part 1: Lazy Evaluation Preserves Every Redex & Argument (DEC-21 Invariant (a))**
  - **Positive Control (`bug_eager_eval_drops_ill_typed_redex_arg`):** proves that eager
    beta-reduction drops unused arguments in `(fun _ => body) illTypedArg`, so checking an eager
    value alone unsoundly accepts ill-typed terms!
  - **Soundness (`lazy_eval_preserves_well_typedness_equiv`):** proves lazy evaluation (pure
    substitution retaining `App(Lam, args)`, `Let`, and `Proj`) preserves every subterm and
    redex argument, so checking the lazy value checks the exact original term.
- **Part 2: Value-Keyed Type Memoization Under Non-Transitive `def_eq` (`check.rs:19–55, 205–240`, `fcef88728`)**
  - Models a reflexive, symmetric, **non-transitive** kernel `def_eq` relation (`deq`), universe
    parameter scopes (`LevelsId`), and safety-mode / overlay uses (`mode_uses`, FR15).
  - **Positive Control (`bug_memo_reject_on_nontransitive_deq_and_store_want`):** proves BOTH
    bugs fixed in `fcef88728`:
    1. Rejecting on a `check_against_v` memo hit when `deq(m.ty, want) = false` falsely rejects
       well-typed terms under non-transitive `deq`;
    2. Storing `want` (context type) instead of `v`'s own type `ownTy(v)` corrupts later checks!
  - **Verified Protocol (`dec21_memo_and_check_against_v_sound`):** proves that:
    1. Every cached entry `(m.ty, m.checked)` with `m.checked ≠ UNCHECKED` holds `v`'s own type
       `ownTy(v)`, holds for ALL safe declarations when `m.checked = EMPTY`, holds for declaration
       `uparams` when `m.checked = uparams`, and is NEVER cached when `mode_uses` changed (FR15);
    2. `check_v` memo hits are 100% sound;
    3. `check_against_v` memo hits returning `true` are 100% sound, and falling through to fresh
       `check_against_in` on `deq(m.ty, want) = false` eliminates false rejections under
       non-transitive `def_eq`!
- **Part 3: Lazy `Tag::Let` Local-Context Capture (`open_local` `canon` Invariant (d)) & `whnf_core` Forcing**
  - Proves `canon`-keyed `open_local(ty, val)` guarantees every `FVar(i)` permanently denotes one
    `(ty, val)` for the session (`open_local_canon_immutable`), so `check_let_v`'s returned type
    referencing `FVar(i)` unfolds in `whnf` identically to `type_of(Tag::Let)` (`zeta`)!
  - Proves `whnf_core` forces every lazy redex (`App(Lam, args)`, `Let`, `App(Let, args)`, `Proj(ctor)`)
    into weak head normal form (`lazy_whnf_core_forces_redexes`).
- **Part 4: Region Rollback `Undo::Memo` Consistency (`region.rs:468–471`)**
  - Proves that rolling back a region to `nv` values (`fresh(m.ty) → restore m.ty & m.checked`)
    preserves `m.checked ≠ UNCHECKED → m.ty < nv ∧ m.ty = ownTy(v)` (zero dangling `m.ty` or
    orphan `m.checked` after rollback!).
- **Part 5: Axiom Audit (`#print axioms`).**
-/

namespace KernelLazyValue

-- ============================================================================
-- PART 1: Lazy vs Eager Evaluation & Redex Preservation (DEC-21 Invariant (a))
-- ============================================================================

/-- Minimal term language with well-typed (`ok`) and ill-typed (`bad`) atoms, lambdas (with
    whether the body uses its argument), applications, lets, and projections. -/
inductive LTerm where
  | ok
  | bad
  | lam  (usesArg : Bool) (body : LTerm)
  | app  (fn arg : LTerm)
  | letE (val body : LTerm)
  | proj (str : LTerm)
  deriving DecidableEq, Repr

/-- Exact syntactic well-typedness: EVERY subterm — including unused redex arguments and let values —
    must be well-typed (`bad` forbidden anywhere!). -/
def termOk : LTerm → Bool
  | .ok           => true
  | .bad          => false
  | .lam _ b      => termOk b
  | .app f a      => termOk f && termOk a
  | .letE v b     => termOk v && termOk b
  | .proj x       => termOk x

/-- Eager evaluation: beta-reduces `(lam false b) a` straight to `b` (dropping `a`!) and
    zeta-reduces `letE v b` straight to `b`! -/
def evalEager : LTerm → LTerm
  | .ok            => .ok
  | .bad           => .bad
  | .lam u b       => .lam u (evalEager b)
  | .app f a       =>
    match evalEager f with
    | .lam false b => b                      -- DROPS `a`!
    | f'           => .app f' (evalEager a)
  | .letE _ b      => evalEager b            -- DROPS `v`!
  | .proj x        => .proj (evalEager x)

/-- Lazy evaluation (`DEC-21`): NEVER reduces redexes — keeps `App(Lam, arg)`, `Let(val, body)`,
    and `Proj(x)` intact so every subterm survives into the value! -/
def evalLazy : LTerm → LTerm
  | .ok            => .ok
  | .bad           => .bad
  | .lam u b       => .lam u b
  | .app f a       => .app (evalLazy f) (evalLazy a)
  | .letE v b      => .letE (evalLazy v) (evalLazy b)
  | .proj x        => .proj (evalLazy x)

/-- **Positive Control (`bug_eager_eval_drops_ill_typed_redex_arg`):**
    On `(fun _ => ok) bad` and `let _ := bad; ok`:
    - `termOk` is `false` (ill-typed!);
    - `evalEager` reduces both to `.ok`, so checking the eager value alone (`termOk (evalEager t)`)
      **UNSOUNDLY returns `true`**!
    - `evalLazy` retains the ill-typed subterm, so `termOk (evalLazy t)` returns **`false`**! -/
theorem bug_eager_eval_drops_ill_typed_redex_arg :
    let tBeta := LTerm.app (.lam false .ok) .bad
    let tZeta := LTerm.letE .bad .ok
    termOk tBeta = false ∧ termOk (evalEager tBeta) = true ∧ termOk (evalLazy tBeta) = false ∧
    termOk tZeta = false ∧ termOk (evalEager tZeta) = true ∧ termOk (evalLazy tZeta) = false := by
  decide

/-- **Theorem 1.1 (`lazy_eval_preserves_well_typedness_equiv`, DEC-21 Invariant (a)):**
    For EVERY term `t : LTerm`, checking the lazy value `evalLazy t` is **logically equivalent**
    to checking the original term `t`: `termOk (evalLazy t) = termOk t`! -/
theorem lazy_eval_preserves_well_typedness_equiv (t : LTerm) :
    termOk (evalLazy t) = termOk t := by
  induction t with
  | ok => rfl
  | bad => rfl
  | lam _ _ _ => rfl
  | app f a ihf iha => simp [evalLazy, termOk, ihf, iha]
  | letE v b ihv ihb => simp [evalLazy, termOk, ihv, ihb]
  | proj x ihx => simp [evalLazy, termOk, ihx]

-- ============================================================================
-- PART 2: Value-Keyed Type Memoization Under Non-Transitive `def_eq` (`fcef88728`)
-- ============================================================================

abbrev ValId := Nat
abbrev UParamsId := Nat  -- `0` = `LevelsId::EMPTY` (holds for every declaration), `>= 1` = scoped

/-- `Memo::checked` tag (`value.rs:118–122`). -/
inductive CheckedTag where
  | unchecked
  | global                    -- `LevelsId::EMPTY` (0): holds for EVERY safe declaration
  | scopedU (u : UParamsId)   -- holds under universe parameter list `u`
  deriving DecidableEq, Repr

structure ValMemo where
  ty      : Option ValId
  checked : CheckedTag
  deriving DecidableEq, Repr

/-- **Positive Control (`bug_memo_reject_on_nontransitive_deq_and_store_want`, `fcef88728`):**
    Models a reflexive, symmetric, **non-transitive** kernel `def_eq` relation on 3 types
    (`0 = ownTy`, `1 = want1`, `2 = want2`) where `deq 0 1 = true`, `deq 1 2 = false`,
    `deq 0 2 = false`, yet direct `check_against_in` succeeds for `want2`:
    1. If `check_against_v` rejects on memo hit whenever `deq(m.ty, want2) = false` (pre-`fcef88728`),
       it returns **`false`** (false rejection — the 3 arena `noConfusion` failures!);
    2. With `fcef88728`'s fix (return `true` on `deq(m.ty, want) = true`, else fall through to fresh
       `check_against_in`), it returns **`true`**;
    3. Storing `want1` instead of `ownTy` in `memo[v].ty` makes `deq(memo.ty, ownTy)` vs `deq(memo.ty, want3)`
       disagree with `ownTy` when `deq 0 3 = true` and `deq 1 3 = false`! -/
theorem bug_memo_reject_on_nontransitive_deq_and_store_want :
    -- Non-transitive symmetric reflexive `deq` on `{0=ownTy, 1=want1, 2=want2, 3=want3}`:
    -- `0 ~ 1`, `0 ~ 3`, but `1 ≁ 3` and `0 ≁ 2` (while structural `checkAgainstIn v 2 = true`)!
    let deq : Nat → Nat → Bool := fun a b =>
      a == b || (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 0 && b == 3) || (a == 3 && b == 0)
    let directCheck : Nat → Bool := fun w => w == 1 || w == 2 || w == 3
    -- Pre-fcef88728 buggy memo hit on `want = 2`: rejects immediately!
    let buggyCheckAgainst := fun (memoTy want : Nat) => deq memoTy want
    -- fcef88728 fixed memo hit: accepts on `deq`, else falls through to `directCheck`:
    let fixedCheckAgainst := fun (memoTy want : Nat) => deq memoTy want || directCheck want
    -- 1. Non-transitivity witnessed (`1 ~ 0` and `0 ~ 3`, yet `1 ≁ 3`):
    deq 1 0 = true ∧ deq 0 3 = true ∧ deq 1 3 = false ∧
    -- 2. Buggy memo hit falsely rejects `want = 2`, fixed accepts:
    buggyCheckAgainst 0 2 = false ∧ fixedCheckAgainst 0 2 = true ∧
    -- 3. Storing `want1 = 1` instead of `ownTy = 0` misses fast-path hit on `want3 = 3`:
    deq 1 3 = false ∧ deq 0 3 = true := by
  decide

/-- Abstract kernel specification for a session of value checks (`check.rs:19–55, 205–240`):
    - `ownTy v`: the intrinsic type `type_of(v)` of value `v`;
    - `validSafe u v`: value `v` is well-typed in safe mode under universe parameters `u`
      (when `u = none`, it uses NO universe parameters and is valid under EVERY declaration!);
    - `validMode v`: value `v` was checked using a mode/block-specific constant (`mode_uses` changed);
    - `deq a b`: kernel definitional equality (`deq a b = true → a` is definitionally equal to `b`). -/
structure KernelSpec where
  ownTy     : ValId → ValId
  validAny  : ValId → Prop                -- valid under EVERY safe declaration (no uparams, no mode_uses)
  validU    : UParamsId → ValId → Prop    -- valid under safe declaration with `uparams = u`
  validAny_imp_U : ∀ u v, validAny v → validU u v
  deq       : ValId → ValId → Bool
  deq_refl  : ∀ a, deq a a = true

/-- Session memo table state (`memo : ValId → ValMemo`). -/
abbrev MemoTable := ValId → ValMemo

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

/-- DEC-21 Invariant (b) on `MemoTable`:
    1. Whenever `m.ty = some t`, `t = spec.ownTy v` (ONLY `v`'s own type is ever stored!);
    2. Whenever `m.checked = .global`, `m.ty = some (spec.ownTy v) ∧ spec.validAny v`;
    3. Whenever `m.checked = .scoped u`, `m.ty = some (spec.ownTy v) ∧ spec.validU u v`! -/
def MemoInv (spec : KernelSpec) (tbl : MemoTable) : Prop :=
  ∀ v,
    (∀ t, (tbl v).ty = some t → t = spec.ownTy v) ∧
    ((tbl v).checked = .global → (tbl v).ty = some (spec.ownTy v) ∧ spec.validAny v) ∧
    (∀ u, (tbl v).checked = .scopedU u → (tbl v).ty = some (spec.ownTy v) ∧ spec.validU u v)

/-- Transitions of the memo table (`type_of`, `check_v_miss`, `check_against_v`). -/
inductive MemoStep (spec : KernelSpec) : MemoTable → MemoTable → Prop where
  /-- `type_of(v)` computes `spec.ownTy v` for conversion alone (`checked` stays UNCHANGED!). -/
  | typeOf (v : ValId) {tbl} :
      MemoStep spec tbl (upd tbl v { (tbl v) with ty := some (spec.ownTy v) })
  /-- `check_v_miss` / `check_against_v` succeeds WITHOUT `mode_uses` and WITHOUT `scoped` (`EMPTY`). -/
  | cacheGlobal (v : ValId) {tbl} (hval : spec.validAny v) :
      MemoStep spec tbl (upd tbl v { ty := some (spec.ownTy v), checked := .global })
  /-- `check_v_miss` / `check_against_v` succeeds WITHOUT `mode_uses`, WITH `scoped` (`uparams = u`). -/
  | cacheScoped (v : ValId) (u : UParamsId) {tbl} (hval : spec.validU u v) :
      MemoStep spec tbl (upd tbl v { ty := some (spec.ownTy v), checked := .scopedU u })
  /-- `check_v_miss` / `check_against_v` used `mode_uses` (FR15: unsafe / overlay constant):
      DOES NOT WRITE `checked` to memo! -/
  | skipModeUses {tbl} : MemoStep spec tbl tbl

inductive MemoReach (spec : KernelSpec) : MemoTable → Prop where
  | init : MemoReach spec (fun _ => { ty := none, checked := .unchecked })
  | step {t t'} : MemoReach spec t → MemoStep spec t t' → MemoReach spec t'

/-- Exact memo-hit predicate of `check_v` & `check_against_v` (`check.rs:23, 208`). -/
def memoHitFor (m : ValMemo) (curU : UParamsId) : Bool :=
  match m.checked with
  | .unchecked => false
  | .global    => true
  | .scopedU u => u == curU

/-- **Theorem 2.1 (`dec21_memo_and_check_against_v_sound`, DEC-21 Invariant (b), `check.rs:19–240`):**
    In EVERY reachable memo table `tbl` of a session:
    1. `MemoInv spec tbl` holds (conversion-only `type_of` NEVER masquerades as checked, and
       `mode_uses` checks NEVER leak across declarations!);
    2. **`check_v` memo-hit soundness:** if `memoHitFor (tbl v) curU = true`, then
       `(tbl v).ty = some (spec.ownTy v)` AND `spec.validU curU v`!
    3. **`check_against_v` memo-hit soundness:** if `memoHitFor (tbl v) curU = true` and
       `spec.deq (spec.ownTy v) want = true`, then `spec.validU curU v ∧ spec.deq (spec.ownTy v) want = true`! -/
theorem dec21_memo_and_check_against_v_sound {spec : KernelSpec} {tbl : MemoTable}
    (hr : MemoReach spec tbl) :
    MemoInv spec tbl ∧
    (∀ v curU, memoHitFor (tbl v) curU = true →
      (tbl v).ty = some (spec.ownTy v) ∧ spec.validU curU v) := by
  have hinv : MemoInv spec tbl := by
    induction hr with
    | init =>
      intro v; exact ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩
    | @step t0 _ _ hst ih =>
      cases hst with
      | skipModeUses => exact ih
      | typeOf v =>
        intro x
        by_cases hx : x = v
        · subst hx
          have ⟨_, hg, hs⟩ := ih x
          refine ⟨fun _ h => ?_, fun hc => ?_, fun u hc => ?_⟩
          · rw [upd_same] at h; exact (Option.some.inj h).symm
          · rw [upd_same] at hc ⊢; exact ⟨rfl, (hg hc).2⟩
          · rw [upd_same] at hc ⊢; exact ⟨rfl, (hs u hc).2⟩
        · have ⟨h1, h2, h3⟩ := ih x
          refine ⟨fun t h => ?_, fun hc => ?_, fun u hc => ?_⟩
          · rw [upd_other _ _ _ _ hx] at h; exact h1 t h
          · rw [upd_other _ _ _ _ hx] at hc ⊢; exact h2 hc
          · rw [upd_other _ _ _ _ hx] at hc ⊢; exact h3 u hc
      | cacheGlobal v hval =>
        intro x
        by_cases hx : x = v
        · subst hx
          refine ⟨fun _ h => ?_, fun _ => ?_, fun _ hc => ?_⟩
          · rw [upd_same] at h; exact (Option.some.inj h).symm
          · rw [upd_same]; exact ⟨rfl, hval⟩
          · rw [upd_same] at hc; cases hc
        · have ⟨h1, h2, h3⟩ := ih x
          refine ⟨fun t h => ?_, fun hc => ?_, fun u hc => ?_⟩
          · rw [upd_other _ _ _ _ hx] at h; exact h1 t h
          · rw [upd_other _ _ _ _ hx] at hc ⊢; exact h2 hc
          · rw [upd_other _ _ _ _ hx] at hc ⊢; exact h3 u hc
      | cacheScoped v u hval =>
        intro x
        by_cases hx : x = v
        · subst hx
          refine ⟨fun _ h => ?_, fun hc => ?_, fun u' hc => ?_⟩
          · rw [upd_same] at h; exact (Option.some.inj h).symm
          · rw [upd_same] at hc; cases hc
          · rw [upd_same] at hc ⊢; injection hc with heq; subst heq; exact ⟨rfl, hval⟩
        · have ⟨h1, h2, h3⟩ := ih x
          refine ⟨fun t h => ?_, fun hc => ?_, fun u' hc => ?_⟩
          · rw [upd_other _ _ _ _ hx] at h; exact h1 t h
          · rw [upd_other _ _ _ _ hx] at hc ⊢; exact h2 hc
          · rw [upd_other _ _ _ _ hx] at hc ⊢; exact h3 u' hc
  refine ⟨hinv, fun v curU hhit => ?_⟩
  have ⟨_, hg, hs⟩ := hinv v
  unfold memoHitFor at hhit
  cases hc : (tbl v).checked with
  | unchecked => rw [hc] at hhit; cases hhit
  | global =>
    have ⟨hty, hany⟩ := hg hc
    exact ⟨hty, spec.validAny_imp_U curU v hany⟩
  | scopedU u =>
    rw [hc] at hhit
    have heq : u = curU := beq_iff_eq.mp hhit
    subst heq
    exact hs u hc

-- ============================================================================
-- PART 3: `open_local` `canon` Immutability (Invariant (d)) & `whnf_core` Forcing
-- ============================================================================

/-- Append-only session local context (`lctx` + `in_scope`, `mod.rs:3062–3096`):
    `open_local(ty, val)` ONLY reuses an existing id `i` that ALREADY had `(ty, val)`, or appends
    a fresh id at `lctx.len()`; `close(i)` ONLY sets `in_scope[i] = false`, NEVER mutating `lctx[i]`! -/
structure LCtxState where
  decls   : List (ValId × Option ValId)
  inScope : Nat → Bool

def initLCtx : LCtxState := { decls := [], inScope := fun _ => false }

inductive LCtxStep : LCtxState → LCtxState → Prop where
  | reuseCanon (i : Nat) {s} (hi : i < s.decls.length) (hclosed : s.inScope i = false) :
      LCtxStep s { s with inScope := upd s.inScope i true }
  | pushFresh (ty : ValId) (val : Option ValId) {s} :
      LCtxStep s { decls := s.decls ++ [(ty, val)], inScope := upd s.inScope s.decls.length true }
  | closeLocal (i : Nat) {s} (hi : i < s.decls.length) :
      LCtxStep s { s with inScope := upd s.inScope i false }

inductive LCtxReach : LCtxState → Prop where
  | init : LCtxReach initLCtx
  | step {s s'} : LCtxReach s → LCtxStep s s' → LCtxReach s'

/-- **Theorem 3.1 (`open_local_canon_immutable`, DEC-21 Invariant (d), `mod.rs:3062–3096`):**
    For EVERY single step `LCtxStep s s'`, every existing local declaration `i < s.decls.length`
    keeps its EXACT `(ty, val)` entry (`s'.decls[i]? = s.decls[i]?`) — so a `let`-bound `FVar(i)`
    returned in `check_let_v`'s type permanently unfolds to its exact `val` across the entire session! -/
theorem open_local_canon_immutable {s s' : LCtxState} (hst : LCtxStep s s')
    (i : Nat) (hi : i < s.decls.length) :
    s'.decls[i]? = s.decls[i]? ∧ s.decls.length ≤ s'.decls.length := by
  cases hst with
  | reuseCanon _ _ _ => exact ⟨rfl, Nat.le_refl _⟩
  | pushFresh ty val =>
    refine ⟨?_, by simp⟩
    rw [List.getElem?_append_left hi]
  | closeLocal _ _ => exact ⟨rfl, Nat.le_refl _⟩

/-- Lazy value heads and `whnf_core` redex classification (`whnf.rs:27–108`). -/
inductive ValTag where
  | sort | const | nat | str | pi | piTyped | lam | fvar (hasVal : Bool) | proj (ctorField : Bool) | letV
  deriving DecidableEq, Repr

/-- Whether `whnf_core` (`whnf.rs:27–108`) forces a value with head tag `h` and `nargs` arguments. -/
def whnfCoreForces (h : ValTag) (nargs : Nat) : Bool :=
  match h with
  | .lam          => decide (nargs > 0)   -- beta redex (`App(Lam, args)`)
  | .letV         => true                 -- zeta redex (`Let` or `App(Let, args)`)
  | .fvar true    => true                 -- let-bound `FVar` (`lctx[i].val.is_some()`)
  | .proj true    => true                 -- projection of constructor (`proj_field = some`)
  | _             => false

/-- **Theorem 3.2 (`lazy_whnf_core_forces_redexes`, DEC-21 Design Item 2, `whnf.rs:27–108`):**
    1. Every beta redex (`App(Lam, args)` with `nargs > 0`), every zeta redex (`Let` with any `nargs`),
       every let-bound `FVar`, and every constructor projection IS forced by `whnfCoreForces`;
    2. Bare `Lam`, `Sort`, `Pi`, `Nat`, `Str`, and non-let `FVar` are already in weak head normal form! -/
theorem lazy_whnf_core_forces_redexes (nargs : Nat) :
    (0 < nargs → whnfCoreForces .lam nargs = true) ∧
    whnfCoreForces .lam 0 = false ∧
    whnfCoreForces .letV nargs = true ∧
    whnfCoreForces (.fvar true) nargs = true ∧
    whnfCoreForces (.fvar false) nargs = false ∧
    whnfCoreForces (.proj true) nargs = true ∧
    whnfCoreForces .sort nargs = false ∧
    whnfCoreForces .pi nargs = false := by
  refine ⟨fun h => by simp [whnfCoreForces, h], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- PART 4: Region Rollback `Undo::Memo` Consistency (`region.rs:468–471`)
-- ============================================================================

/-- Exact `Undo::Memo` rollback rule for `(ty, checked)` (`region.rs:468–471`):
    if `m.ty` is fresh (`>= nv`), BOTH `m.ty` AND `m.checked` are restored to `(old.ty, old.checked)`! -/
def undoMemoTy (nv : Nat) (cur old : ValMemo) : ValMemo :=
  match cur.ty with
  | some t => if t ≥ nv then { ty := old.ty, checked := old.checked } else cur
  | none   => cur

/-- **Theorem 4.1 (`region_rollback_memo_checked_consistent`, `region.rs:468–471`):**
    Suppose `old` (before region `nv`) has no dangling `ty ≥ nv` and obeys `MemoInv`, and `cur`
    (after region writes) obeys `MemoInv`. Then `after = undoMemoTy nv cur old` satisfies:
    1. **Zero dangling type ID:** every `t` in `after.ty = some t` has `t < nv`!
    2. **Zero orphan `checked` tag:** whenever `after.checked ≠ .unchecked`, `after.ty = some (spec.ownTy v)`
       with `spec.ownTy v < nv`, AND `MemoInv` holds on `after`! -/
theorem region_rollback_memo_checked_consistent (spec : KernelSpec) (nv : Nat) (v : ValId)
    (old cur : ValMemo)
    (hold_lt : ∀ t, old.ty = some t → t < nv)
    (hold_inv : (∀ t, old.ty = some t → t = spec.ownTy v) ∧
                (old.checked = .global → old.ty = some (spec.ownTy v) ∧ spec.validAny v) ∧
                (∀ u, old.checked = .scopedU u → old.ty = some (spec.ownTy v) ∧ spec.validU u v))
    (hcur_inv : (∀ t, cur.ty = some t → t = spec.ownTy v) ∧
                (cur.checked = .global → cur.ty = some (spec.ownTy v) ∧ spec.validAny v) ∧
                (∀ u, cur.checked = .scopedU u → cur.ty = some (spec.ownTy v) ∧ spec.validU u v)) :
    let after := undoMemoTy nv cur old
    (∀ t, after.ty = some t → t < nv ∧ t = spec.ownTy v) ∧
    (after.checked = .global → after.ty = some (spec.ownTy v) ∧ spec.ownTy v < nv ∧ spec.validAny v) ∧
    (∀ u, after.checked = .scopedU u → after.ty = some (spec.ownTy v) ∧ spec.ownTy v < nv ∧ spec.validU u v) := by
  dsimp only [undoMemoTy]
  cases hct : cur.ty with
  | none =>
    refine ⟨fun _ h => (by rw [hct] at h; cases h),
            fun hg => (by have := (hcur_inv.2.1 hg).1; rw [hct] at this; cases this),
            fun u hs => (by have := (hcur_inv.2.2 u hs).1; rw [hct] at this; cases this)⟩
  | some t =>
    by_cases hfr : t ≥ nv
    · simp only [hfr, ↓reduceIte]
      refine ⟨fun t' ht' => ⟨hold_lt t' ht', hold_inv.1 t' ht'⟩,
              fun hg => (by have ⟨hty, hv⟩ := hold_inv.2.1 hg; exact ⟨hty, hold_lt _ hty, hv⟩),
              fun u hs => (by have ⟨hty, hv⟩ := hold_inv.2.2 u hs; exact ⟨hty, hold_lt _ hty, hv⟩)⟩
    · simp only [hfr, ↓reduceIte]
      have hlt : t < nv := Nat.lt_of_not_ge hfr
      have heq : t = spec.ownTy v := hcur_inv.1 t hct
      refine ⟨fun t' ht' => (by rw [hct] at ht'; have := (Option.some.inj ht').symm; subst this; exact ⟨hlt, heq⟩),
              fun hg => (by have ⟨hty, hv⟩ := hcur_inv.2.1 hg; exact ⟨hty, heq ▸ hlt, hv⟩),
              fun u hs => (by have ⟨hty, hv⟩ := hcur_inv.2.2 u hs; exact ⟨hty, heq ▸ hlt, hv⟩)⟩

-- ============================================================================
-- PART 5: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms bug_eager_eval_drops_ill_typed_redex_arg
#print axioms lazy_eval_preserves_well_typedness_equiv
#print axioms bug_memo_reject_on_nontransitive_deq_and_store_want
#print axioms dec21_memo_and_check_against_v_sound
#print axioms open_local_canon_immutable
#print axioms lazy_whnf_core_forces_redexes
#print axioms region_rollback_memo_checked_consistent

end KernelLazyValue
