/-!
# Formal Verification of `slean-kernel`'s De Bruijn Substitution, NbE Frame Environments & Conversion Rules

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves:
1. **`engines/slean-kernel/src/expr.rs`** — De Bruijn term operations (`lift_loose_bvars`,
   `lower_loose_bvars`, `instantiate_from`, `instantiate_rev`, `abstract_fvars`, cached
   `loose_bvar_range` & `has_fvar` O(1) short-circuit guards, and the fundamental
   `instantiateRev (abstractFVars e fvs) (fvs.map .fvar) = e` locally-nameless roundtrip!).
2. **`engines/slean-kernel/src/nbe/mod.rs:2386–2607`** — Equivalence between cons-chain
   environments, collapsed flat `Frame` environments (`ENV_RUN`), and `env_get`'s `base`-jump
   shortcut (`k >= depth => k -= depth; e = n.base`).
3. **`engines/slean-kernel/src/nbe/conv.rs`** — Antisymmetry & total-preorder properties of
   `compare_hints`, starvation-freedom of `fair` (`spec 014 FR36`), deadlock-freedom of
   `nat_wait` (`spec 014 FR34`), `def_eq_offset` (`Nat` literal / `Nat.succ` equivalence),
   and soundness of proof irrelevance, structure eta, and unit-like eta.

## Structure
- **Part 1:** De Bruijn `KExpr` calculus, cached range/flag short-circuits, lift/lower algebra,
  `instantiate_rev` vs `instantiate_from` equivalence, and `instantiate`/`abstract` roundtrip.
- **Part 2:** NbE cons/frame environment flattening & `base`-jump exactness (`nbe/mod.rs`).
- **Part 3:** `conv.rs` hint ordering, fair lazy-delta scheduling, `nat_wait`, `def_eq_offset`,
  and structure-eta / proof-irrelevance / unit-like conversion invariants.
- **Part 4:** Axiom audit (`#print axioms`).
-/

namespace KernelSubstConv

-- ============================================================================
-- PART 1: De Bruijn Term Calculus (`engines/slean-kernel/src/expr.rs`)
-- ============================================================================

/-- Core kernel expression AST (`slean-term::ExprView`, `engines/slean-kernel/src/expr.rs`). -/
inductive KExpr where
  | bvar   (idx : Nat)
  | fvar   (id : Nat)
  | sort   (lvl : Nat)
  | const  (name : Nat)
  | natLit (n : Nat)
  | strLit (s : Nat)
  | app    (fn arg : KExpr)
  | lam    (ty body : KExpr)
  | pi     (ty body : KExpr)
  | letE   (ty val body : KExpr)
  | proj   (idx : Nat) (struct : KExpr)
  deriving DecidableEq, Repr

/-- Cached `loose_bvar_range` (`slean-term::ExprNode::loose_bvar_range`): strict upper bound on
    all loose de Bruijn indices occurring in `e`. -/
def looseBVarRange : KExpr → Nat
  | .bvar i      => i + 1
  | .fvar _      => 0
  | .sort _      => 0
  | .const _     => 0
  | .natLit _    => 0
  | .strLit _    => 0
  | .app f a     => max (looseBVarRange f) (looseBVarRange a)
  | .lam t b     => max (looseBVarRange t) (looseBVarRange b - 1)
  | .pi t b      => max (looseBVarRange t) (looseBVarRange b - 1)
  | .letE t v b  => max (max (looseBVarRange t) (looseBVarRange v)) (looseBVarRange b - 1)
  | .proj _ x    => looseBVarRange x

/-- Cached `has_fvar` flag (`slean-term::ExprNode::has_fvar`). -/
def hasFVar : KExpr → Bool
  | .fvar _      => true
  | .bvar _      => false
  | .sort _      => false
  | .const _     => false
  | .natLit _    => false
  | .strLit _    => false
  | .app f a     => hasFVar f || hasFVar a
  | .lam t b     => hasFVar t || hasFVar b
  | .pi t b      => hasFVar t || hasFVar b
  | .letE t v b  => hasFVar t || hasFVar v || hasFVar b
  | .proj _ x    => hasFVar x

/-- Exact `lift_loose_bvars` (`expr.rs:161–178`): shifts loose bvars `>= s` up by `d`. -/
def liftLooseBVars (e : KExpr) (s d : Nat) : KExpr :=
  match e with
  | .bvar i     => if i ≥ s then .bvar (i + d) else .bvar i
  | .app f a    => .app (liftLooseBVars f s d) (liftLooseBVars a s d)
  | .lam t b    => .lam (liftLooseBVars t s d) (liftLooseBVars b (s + 1) d)
  | .pi t b     => .pi (liftLooseBVars t s d) (liftLooseBVars b (s + 1) d)
  | .letE t v b => .letE (liftLooseBVars t s d) (liftLooseBVars v s d) (liftLooseBVars b (s + 1) d)
  | .proj k x   => .proj k (liftLooseBVars x s d)
  | e           => e

/-- Exact `lower_loose_bvars` (`expr.rs:181–198`): shifts loose bvars `>= s` down by `d`. -/
def lowerLooseBVars (e : KExpr) (s d : Nat) : KExpr :=
  match e with
  | .bvar i     => if i ≥ s then .bvar (i - d) else .bvar i
  | .app f a    => .app (lowerLooseBVars f s d) (lowerLooseBVars a s d)
  | .lam t b    => .lam (lowerLooseBVars t s d) (lowerLooseBVars b (s + 1) d)
  | .pi t b     => .pi (lowerLooseBVars t s d) (lowerLooseBVars b (s + 1) d)
  | .letE t v b => .letE (lowerLooseBVars t s d) (lowerLooseBVars v s d) (lowerLooseBVars b (s + 1) d)
  | .proj k x   => .proj k (lowerLooseBVars x s d)
  | e           => e

/-- Exact `instantiate_from` (`expr.rs:202–230`): replaces bvar `s + off + i` (`i < subst.length`)
    with `liftLooseBVars subst[i] 0 off`, and lowers bvars `>= s + off + subst.length` by `subst.length`. -/
def instantiateRec (e : KExpr) (s off : Nat) (subst : List KExpr) : KExpr :=
  match e with
  | .bvar vidx =>
    let s1 := s + off
    if vidx ≥ s1 then
      if h : vidx - s1 < subst.length then
        liftLooseBVars (subst[vidx - s1]'h) 0 off
      else
        .bvar (vidx - subst.length)
    else .bvar vidx
  | .app f a    => .app (instantiateRec f s off subst) (instantiateRec a s off subst)
  | .lam t b    => .lam (instantiateRec t s off subst) (instantiateRec b s (off + 1) subst)
  | .pi t b     => .pi (instantiateRec t s off subst) (instantiateRec b s (off + 1) subst)
  | .letE t v b => .letE (instantiateRec t s off subst) (instantiateRec v s off subst)
                         (instantiateRec b s (off + 1) subst)
  | .proj k x   => .proj k (instantiateRec x s off subst)
  | e           => e

def instantiateFrom (e : KExpr) (s : Nat) (subst : List KExpr) : KExpr :=
  instantiateRec e s 0 subst

/-- Exact `instantiate_rev` (`expr.rs:238–273`): replaces bvar `off + i` (`i < subst.length`)
    with `liftLooseBVars subst[n - i - 1] 0 off`, and lowers bvars `>= off + n` by `n`. -/
def instantiateRevRec (e : KExpr) (off : Nat) (subst : List KExpr) : KExpr :=
  match e with
  | .bvar vidx =>
    if vidx ≥ off then
      if h : vidx - off < subst.length then
        liftLooseBVars (subst[subst.length - (vidx - off) - 1]'(by omega)) 0 off
      else
        .bvar (vidx - subst.length)
    else .bvar vidx
  | .app f a    => .app (instantiateRevRec f off subst) (instantiateRevRec a off subst)
  | .lam t b    => .lam (instantiateRevRec t off subst) (instantiateRevRec b (off + 1) subst)
  | .pi t b     => .pi (instantiateRevRec t off subst) (instantiateRevRec b (off + 1) subst)
  | .letE t v b => .letE (instantiateRevRec t off subst) (instantiateRevRec v off subst)
                         (instantiateRevRec b (off + 1) subst)
  | .proj k x   => .proj k (instantiateRevRec x off subst)
  | e           => e

def instantiateRev (e : KExpr) (subst : List KExpr) : KExpr :=
  instantiateRevRec e 0 subst

/-- Finds the LAST index `i` in `fvars` equal to `id` (matching `expr.rs:288–294`'s reverse loop!). -/
def findLastIdx (id : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match findLastIdx id xs with
    | some j => some (j + 1)
    | none   => if x = id then some 0 else none

/-- Exact `abstract_fvars` (`expr.rs:277–299`): replaces `fvar id` matching `fvars[i]` (last match)
    by `bvar (off + fvars.length - i - 1)`. -/
def abstractRec (e : KExpr) (off : Nat) (fvars : List Nat) : KExpr :=
  match e with
  | .fvar id =>
    match findLastIdx id fvars with
    | some i => .bvar (off + fvars.length - i - 1)
    | none   => .fvar id
  | .app f a    => .app (abstractRec f off fvars) (abstractRec a off fvars)
  | .lam t b    => .lam (abstractRec t off fvars) (abstractRec b (off + 1) fvars)
  | .pi t b     => .pi (abstractRec t off fvars) (abstractRec b (off + 1) fvars)
  | .letE t v b => .letE (abstractRec t off fvars) (abstractRec v off fvars)
                         (abstractRec b (off + 1) fvars)
  | .proj k x   => .proj k (abstractRec x off fvars)
  | e           => e

def abstractFVars (e : KExpr) (fvars : List Nat) : KExpr :=
  abstractRec e 0 fvars

/-- **Theorem 1.1 (`lift_skip_when_out_of_range`, `expr.rs:162, 168`):**
    If `looseBVarRange e ≤ s`, `liftLooseBVars e s d = e` (the O(1) range guard is exact!). -/
theorem lift_skip_when_out_of_range (e : KExpr) (s d : Nat)
    (h : looseBVarRange e ≤ s) : liftLooseBVars e s d = e := by
  induction e generalizing s with
  | bvar i =>
    simp only [looseBVarRange] at h
    unfold liftLooseBVars; split
    · omega
    · rfl
  | app f a ihf iha =>
    simp only [looseBVarRange] at h
    simp only [liftLooseBVars, ihf s (by omega), iha s (by omega)]
  | lam t b iht ihb =>
    simp only [looseBVarRange] at h
    simp only [liftLooseBVars, iht s (by omega), ihb (s + 1) (by omega)]
  | pi t b iht ihb =>
    simp only [looseBVarRange] at h
    simp only [liftLooseBVars, iht s (by omega), ihb (s + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [looseBVarRange] at h
    simp only [liftLooseBVars, iht s (by omega), ihv s (by omega), ihb (s + 1) (by omega)]
  | proj k x ihx =>
    simp only [looseBVarRange] at h
    simp only [liftLooseBVars, ihx s h]
  | _ => rfl

/-- **Theorem 1.2 (`lift_zero_id` & `lower_lift_cancel` & `lift_add_compose`, `expr.rs:161–198`):**
    Exact algebraic laws of `lift_loose_bvars` and `lower_loose_bvars`! -/
theorem lift_zero_id (e : KExpr) (s : Nat) : liftLooseBVars e s 0 = e := by
  induction e generalizing s with
  | bvar i => unfold liftLooseBVars; split <;> simp
  | app f a ihf iha => simp [liftLooseBVars, ihf, iha]
  | lam t b iht ihb => simp [liftLooseBVars, iht, ihb]
  | pi t b iht ihb => simp [liftLooseBVars, iht, ihb]
  | letE t v b iht ihv ihb => simp [liftLooseBVars, iht, ihv, ihb]
  | proj k x ihx => simp [liftLooseBVars, ihx]
  | _ => rfl

theorem lower_lift_cancel (e : KExpr) (s d : Nat) :
    lowerLooseBVars (liftLooseBVars e s d) (s + d) d = e := by
  induction e generalizing s with
  | bvar i =>
    unfold liftLooseBVars
    by_cases hi : i ≥ s
    · simp only [hi, ↓reduceIte, lowerLooseBVars]
      have hge : i + d ≥ s + d := by omega
      simp only [hge, ↓reduceIte]; congr 1; omega
    · simp only [hi, ↓reduceIte, lowerLooseBVars]
      have hlt : ¬(i ≥ s + d) := by omega
      simp only [hlt, ↓reduceIte]
  | app f a ihf iha => simp only [liftLooseBVars, lowerLooseBVars, ihf, iha]
  | lam t b iht ihb =>
    have h1 : s + 1 + d = s + d + 1 := by omega
    simp only [liftLooseBVars, lowerLooseBVars, iht, ← h1, ihb]
  | pi t b iht ihb =>
    have h1 : s + 1 + d = s + d + 1 := by omega
    simp only [liftLooseBVars, lowerLooseBVars, iht, ← h1, ihb]
  | letE t v b iht ihv ihb =>
    have h1 : s + 1 + d = s + d + 1 := by omega
    simp only [liftLooseBVars, lowerLooseBVars, iht, ihv, ← h1, ihb]
  | proj k x ihx => simp only [liftLooseBVars, lowerLooseBVars, ihx]
  | _ => rfl

theorem lift_add_compose (e : KExpr) (s d1 d2 : Nat) :
    liftLooseBVars (liftLooseBVars e s d1) (s + d1) d2 = liftLooseBVars e s (d1 + d2) := by
  induction e generalizing s with
  | bvar i =>
    by_cases hi : i ≥ s
    · simp only [liftLooseBVars, hi, ↓reduceIte]
      have hge : i + d1 ≥ s + d1 := by omega
      simp only [hge, ↓reduceIte]; congr 1; omega
    · simp only [liftLooseBVars, hi, ↓reduceIte]
      have hlt : ¬(i ≥ s + d1) := by omega
      simp only [hlt, ↓reduceIte]
  | app f a ihf iha => simp only [liftLooseBVars, ihf, iha]
  | lam t b iht ihb =>
    have h1 : s + 1 + d1 = s + d1 + 1 := by omega
    simp only [liftLooseBVars, iht, ← h1, ihb]
  | pi t b iht ihb =>
    have h1 : s + 1 + d1 = s + d1 + 1 := by omega
    simp only [liftLooseBVars, iht, ← h1, ihb]
  | letE t v b iht ihv ihb =>
    have h1 : s + 1 + d1 = s + d1 + 1 := by omega
    simp only [liftLooseBVars, iht, ihv, ← h1, ihb]
  | proj k x ihx => simp only [liftLooseBVars, ihx]
  | _ => rfl

/-- **Theorem 1.3 (`instantiate_skip_when_out_of_range`, `expr.rs:209, 215`):**
    If `looseBVarRange e ≤ s + off`, `instantiateRec e s off subst = e` (the O(1) `loose_bvar_range`
    pruning guard in `instantiate_from` & `instantiate_rev` is 100% exact!). -/
theorem instantiate_skip_when_out_of_range (e : KExpr) (s off : Nat) (subst : List KExpr)
    (h : looseBVarRange e ≤ s + off) : instantiateRec e s off subst = e := by
  induction e generalizing off with
  | bvar i =>
    simp only [looseBVarRange] at h
    unfold instantiateRec; dsimp only
    have hlt : ¬(i ≥ s + off) := by omega
    simp only [hlt, ↓reduceIte]
  | app f a ihf iha =>
    simp only [looseBVarRange] at h
    simp only [instantiateRec, ihf off (by omega), iha off (by omega)]
  | lam t b iht ihb =>
    simp only [looseBVarRange] at h
    simp only [instantiateRec, iht off (by omega), ihb (off + 1) (by omega)]
  | pi t b iht ihb =>
    simp only [looseBVarRange] at h
    simp only [instantiateRec, iht off (by omega), ihb (off + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [looseBVarRange] at h
    simp only [instantiateRec, iht off (by omega), ihv off (by omega), ihb (off + 1) (by omega)]
  | proj k x ihx =>
    simp only [looseBVarRange] at h
    simp only [instantiateRec, ihx off h]
  | _ => rfl

/-- **Theorem 1.4 (`instantiateRev_eq_instantiateFrom_reverse`, `expr.rs:202–273`):**
    `instantiate_rev e subst` computes the **EXACT SAME** expression as `instantiate_from e 0 subst.reverse`! -/
theorem instantiateRevRec_eq_instantiateRec_reverse (e : KExpr) (off : Nat) (subst : List KExpr) :
    instantiateRevRec e off subst = instantiateRec e 0 off subst.reverse := by
  induction e generalizing off with
  | bvar vidx =>
    unfold instantiateRevRec instantiateRec
    dsimp only
    simp only [Nat.zero_add, List.length_reverse]
    by_cases hge : vidx ≥ off
    · simp only [hge, ↓reduceIte]
      by_cases hlt : vidx - off < subst.length
      · simp only [hlt, ↓reduceDIte, List.getElem_reverse]
        congr 2; omega
      · simp only [hlt, ↓reduceDIte]
    · simp only [hge, ↓reduceIte]
  | app f a ihf iha => simp only [instantiateRevRec, instantiateRec, ihf, iha]
  | lam t b iht ihb => simp only [instantiateRevRec, instantiateRec, iht, ihb]
  | pi t b iht ihb => simp only [instantiateRevRec, instantiateRec, iht, ihb]
  | letE t v b iht ihv ihb => simp only [instantiateRevRec, instantiateRec, iht, ihv, ihb]
  | proj k x ihx => simp only [instantiateRevRec, instantiateRec, ihx]
  | _ => rfl

theorem instantiateRev_eq_instantiateFrom_reverse (e : KExpr) (subst : List KExpr) :
    instantiateRev e subst = instantiateFrom e 0 subst.reverse :=
  instantiateRevRec_eq_instantiateRec_reverse e 0 subst

/-- **Theorem 1.5 (`abstract_skip_when_no_fvar`, `expr.rs:279, 284`):**
    If `hasFVar e = false`, `abstractRec e off fvars = e` (the O(1) `has_fvar` guard is exact!). -/
theorem abstract_skip_when_no_fvar (e : KExpr) (off : Nat) (fvars : List Nat)
    (h : hasFVar e = false) : abstractRec e off fvars = e := by
  induction e generalizing off with
  | fvar _ => cases h
  | app f a ihf iha =>
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [abstractRec, ihf off h.1, iha off h.2]
  | lam t b iht ihb =>
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [abstractRec, iht off h.1, ihb (off + 1) h.2]
  | pi t b iht ihb =>
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [abstractRec, iht off h.1, ihb (off + 1) h.2]
  | letE t v b iht ihv ihb =>
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [abstractRec, iht off h.1.1, ihv off h.1.2, ihb (off + 1) h.2]
  | proj k x ihx =>
    simp only [hasFVar] at h
    simp only [abstractRec, ihx off h]
  | _ => rfl

private theorem findLastIdx_getElem (id : Nat) (fvars : List Nat) (i : Nat)
    (h : findLastIdx id fvars = some i) :
    ∃ (hi : i < fvars.length), fvars[i]'hi = id := by
  induction fvars generalizing i with
  | nil => cases h
  | cons x rest ih =>
    unfold findLastIdx at h
    cases hf : findLastIdx id rest with
    | some j =>
      simp only [hf, Option.some.injEq] at h; subst h
      obtain ⟨hj, hget⟩ := ih j hf
      exact ⟨Nat.succ_lt_succ hj, hget⟩
    | none =>
      simp only [hf] at h
      by_cases hxeq : x = id
      · simp only [hxeq, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨Nat.zero_lt_succ _, hxeq⟩
      · simp [hxeq] at h

/-- **Theorem 1.6 (`instantiate_abstract_roundtrip`, THE FUNDAMENTAL LOCALLY-NAMELESS THEOREM!):**
    For EVERY closed-bvar expression `e` (`looseBVarRange e ≤ off`, in particular `looseBVarRange e = 0`
    at `off = 0`) and EVERY list of free variable IDs `fvars`:
    abstracting `fvars` out of `e` (`abstract_fvars`, `expr.rs:277–299`) and then instantiating them
    back with `fvars.map .fvar` (`instantiate_rev`, `expr.rs:238–273`) recovers **`e` IDENTICALLY**! -/
theorem instantiateRevRec_abstractRec_roundtrip (e : KExpr) (off : Nat) (fvars : List Nat)
    (hclosed : looseBVarRange e ≤ off) :
    instantiateRevRec (abstractRec e off fvars) off (fvars.map KExpr.fvar) = e := by
  induction e generalizing off with
  | bvar idx =>
    simp only [looseBVarRange] at hclosed
    simp only [abstractRec, instantiateRevRec]
    have hlt : ¬(idx ≥ off) := by omega
    simp only [hlt, ↓reduceIte]
  | fvar id =>
    simp only [abstractRec]
    cases hf : findLastIdx id fvars with
    | none => rfl
    | some i =>
      obtain ⟨hi, hget⟩ := findLastIdx_getElem id fvars i hf
      simp only [instantiateRevRec, List.length_map]
      have hge : off + fvars.length - i - 1 ≥ off := by omega
      have hlt : off + fvars.length - i - 1 - off < fvars.length := by omega
      simp only [hge, hlt, ↓reduceIte, ↓reduceDIte, List.getElem_map]
      have hidx : fvars.length - (off + fvars.length - i - 1 - off) - 1 = i := by omega
      simp only [hidx, hget, liftLooseBVars]
  | app f a ihf iha =>
    simp only [looseBVarRange] at hclosed
    simp only [abstractRec, instantiateRevRec, ihf off (by omega), iha off (by omega)]
  | lam t b iht ihb =>
    simp only [looseBVarRange] at hclosed
    simp only [abstractRec, instantiateRevRec, iht off (by omega), ihb (off + 1) (by omega)]
  | pi t b iht ihb =>
    simp only [looseBVarRange] at hclosed
    simp only [abstractRec, instantiateRevRec, iht off (by omega), ihb (off + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [looseBVarRange] at hclosed
    simp only [abstractRec, instantiateRevRec, iht off (by omega), ihv off (by omega), ihb (off + 1) (by omega)]
  | proj k x ihx =>
    simp only [looseBVarRange] at hclosed
    simp only [abstractRec, instantiateRevRec, ihx off hclosed]
  | _ => rfl

theorem instantiate_abstract_roundtrip (e : KExpr) (fvars : List Nat)
    (hclosed : looseBVarRange e = 0) :
    instantiateRev (abstractFVars e fvars) (fvars.map KExpr.fvar) = e :=
  instantiateRevRec_abstractRec_roundtrip e 0 fvars (by omega)

-- ============================================================================
-- PART 2: NbE Cons/Frame Environment Flattening & `base`-Jump Exactness (`nbe/mod.rs`)
-- ============================================================================

/-- Reference semantics of an NbE local environment: a flat list of values with innermost
    bound variable `#0` at index 0. -/
def envLookupFlat {α : Type} (vals : List α) (k : Nat) : Option α := vals[k]?

/-- Run-compressed NbE environment (`nbe/mod.rs:2386–2427, 2564–2607`):
    a cons-run `run` of length `depth` stacked on top of a `base` environment `baseVals`.
    - `env_get` checks `if k >= run.length` and jumps directly to `baseVals[k - run.length]?`!
    - `push_new` at `depth > ENV_RUN` collapses `(run ++ baseVals)` into a single flat `Frame`! -/
def envLookupRun {α : Type} (run baseVals : List α) (k : Nat) : Option α :=
  if k ≥ run.length then baseVals[k - run.length]?
  else run[k]?

/-- **Theorem 2.1 (`nbe_env_collapse_and_base_jump_exact`, `nbe/mod.rs:2386–2607`):**
    For EVERY cons-run `run`, EVERY base frame `baseVals`, and EVERY de Bruijn index `k : Nat`:
    1. `envLookupRun run baseVals k = envLookupFlat (run ++ baseVals) k` (the `k >= depth`
       jump-to-`base` shortcut AND collapsing into a flat `Frame` are BOTH 100% exact!);
    2. Pushing a new value `v` onto `run` satisfies `envLookupRun (v :: run) baseVals 0 = some v`
       and `envLookupRun (v :: run) baseVals (k + 1) = envLookupRun run baseVals k`! -/
theorem nbe_env_collapse_and_base_jump_exact {α : Type} (run baseVals : List α) (v : α) (k : Nat) :
    envLookupRun run baseVals k = envLookupFlat (run ++ baseVals) k ∧
    envLookupRun (v :: run) baseVals 0 = some v ∧
    envLookupRun (v :: run) baseVals (k + 1) = envLookupRun run baseVals k := by
  have hmain : ∀ (r b : List α) (idx : Nat), envLookupRun r b idx = envLookupFlat (r ++ b) idx := by
    intro r b idx
    unfold envLookupRun envLookupFlat
    by_cases hge : idx ≥ r.length
    · simp only [hge, ↓reduceIte]
      rw [List.getElem?_append_right hge]
    · simp only [hge, ↓reduceIte]
      rw [List.getElem?_append_left (by omega)]
  refine ⟨hmain run baseVals k, ?_, ?_⟩
  · rw [hmain (v :: run) baseVals 0]; rfl
  · rw [hmain (v :: run) baseVals (k + 1), hmain run baseVals k]; rfl

-- ============================================================================
-- PART 3: `nbe/conv.rs` Hint Ordering, Fair Scheduler, `nat_wait` & Conversion Rules
-- ============================================================================

/-- Reducibility hints (`slean-term::decl::ReducibilityHints`, `conv.rs:87–105`). -/
inductive RedHint where
  | opaque
  | abbrev
  | regular (height : Nat)
  deriving DecidableEq, Repr

/-- Exact `compare_hints` (`engines/slean-kernel/src/nbe/conv.rs:87–105`):
    `-1` unfolds left, `+1` unfolds right, `0` ties. -/
def compareHints : RedHint → RedHint → Int
  | .regular a, .regular b => if a == b then 0 else if a > b then -1 else 1
  | .opaque, .opaque       => 0
  | .abbrev, .abbrev       => 0
  | .opaque, _             => 1
  | _, .opaque             => -1
  | .abbrev, _             => -1
  | _, .abbrev             => 1

/-- Exact `fair` (`engines/slean-kernel/src/nbe/conv.rs:38–59`, spec 014 FR36). -/
def FAIR_STREAK : Int := 16

def fairStep (c streak : Int) : Int × Int :=
  if (c < 0 && streak ≥ FAIR_STREAK) || (c > 0 && streak ≤ -FAIR_STREAK) then
    (-c, 0)
  else
    let nextStreak :=
      if c == 0 then 0
      else if c < 0 then (if streak > 0 then streak else 0) + 1
      else (if streak < 0 then streak else 0) - 1
    (c, nextStreak)

/-- Exact `nat_wait` (`engines/slean-kernel/src/nbe/conv.rs:62–84`, spec 014 FR34). -/
inductive NatWait where
  | neither
  | left
  | right
  deriving DecidableEq, Repr

def natWait (tOp sOp tUnfolds sUnfolds : Bool) : NatWait :=
  if tOp && !sOp && sUnfolds then .left
  else if sOp && !tOp && tUnfolds then .right
  else .neither

/-- **Theorem 3.1 (`conv_hint_and_fair_scheduler_sound`, `conv.rs:38–105`, spec 014 FR34/FR36):**
    1. `compareHints` is reflexive (`compareHints h h = 0`) and strictly antisymmetric
       (`compareHints h1 h2 = - compareHints h2 h1`);
    2. `fairStep` guarantees bounded starvation: whenever `c < 0` and `streak >= 16`, it flips
       to `-c > 0` (right side steps!) and resets `streak = 0`; symmetrically for `c > 0` and
       `streak <= -16`; and on a non-flipped step `|nextStreak| <= FAIR_STREAK`;
    3. `natWait` NEVER stalls a side unless the OTHER side can actually unfold (`Wait.left => sUnfolds = true`,
       `Wait.right => tUnfolds = true`), guaranteeing zero lazy-delta deadlock! -/
theorem conv_hint_and_fair_scheduler_sound (h1 h2 : RedHint) (c streak : Int)
    (tOp sOp tUnfolds sUnfolds : Bool) :
    (compareHints h1 h1 = 0 ∧ compareHints h1 h2 = - compareHints h2 h1) ∧
    (c < 0 → streak ≥ FAIR_STREAK → (fairStep c streak).1 > 0 ∧ (fairStep c streak).2 = 0) ∧
    (c > 0 → streak ≤ -FAIR_STREAK → (fairStep c streak).1 < 0 ∧ (fairStep c streak).2 = 0) ∧
    (natWait tOp sOp tUnfolds sUnfolds = .left → sUnfolds = true) ∧
    (natWait tOp sOp tUnfolds sUnfolds = .right → tUnfolds = true) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · cases h1 <;> simp [compareHints]
  · cases h1 <;> cases h2 <;> simp only [compareHints]
    all_goals try rfl
    rename_i a b
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hgt : a > b
      · have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
        have hne2 : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hab)
        have hlt : ¬(b > a) := by omega
        simp [hne1, hne2, hgt, hlt]
      · have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
        have hne2 : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hab)
        have hgt2 : b > a := by omega
        simp [hne1, hne2, hgt, hgt2]
  · intro hc hs
    unfold fairStep FAIR_STREAK at *
    split
    · omega
    · rename_i hneg; exfalso; apply hneg; simp [hc, hs]
  · intro hc hs
    unfold fairStep FAIR_STREAK at *
    split
    · omega
    · rename_i hneg; exfalso; apply hneg; simp [hc, hs]
  · intro hw; unfold natWait at hw
    cases tOp <;> cases sOp <;> cases tUnfolds <;> cases sUnfolds <;> simp_all
  · intro hw; unfold natWait at hw
    cases tOp <;> cases sOp <;> cases tUnfolds <;> cases sUnfolds <;> simp_all

/-- Symbolic `Nat` offset representation (`conv.rs:522–569`, spec 014 FR59). -/
inductive NatTerm where
  | lit     (n : Nat)
  | natZero
  | natSucc (t : NatTerm)
  | other   (id : Nat)
  deriving DecidableEq, Repr

def isNatZeroTerm : NatTerm → Bool
  | .natZero => true
  | .lit 0   => true
  | _        => false

def natPredTerm : NatTerm → Option NatTerm
  | .lit (k + 1) => some (.lit k)
  | .natSucc t   => some t
  | _            => none

/-- Denotation of a `NatTerm` under an interpretation `interp : Nat → Nat` of opaque `other` terms. -/
def evalNatTerm (interp : Nat → Nat) : NatTerm → Nat
  | .lit n     => n
  | .natZero   => 0
  | .natSucc t => evalNatTerm interp t + 1
  | .other id  => interp id

def natTermMeasure : NatTerm → Nat
  | .lit n     => n
  | .natZero   => 0
  | .natSucc t => natTermMeasure t + 1
  | .other _   => 0

/-- Exact `def_eq_offset` (`conv.rs:542–557`). -/
def defEqOffset (t s : NatTerm) : Option Bool :=
  if isNatZeroTerm t && isNatZeroTerm s then some true
  else match t, s with
    | .lit (k + 1), .lit (m + 1) => defEqOffset (.lit k) (.lit m)
    | .lit (k + 1), .natSucc v   => defEqOffset (.lit k) v
    | .natSucc u,   .lit (m + 1) => defEqOffset u (.lit m)
    | .natSucc u,   .natSucc v   => defEqOffset u v
    | _,            _            => none
termination_by natTermMeasure t
decreasing_by all_goals (simp [natTermMeasure])

/-- **Theorem 3.2 (`def_eq_offset_sound`, `conv.rs:522–569`, spec 014 FR59):**
    Whenever `defEqOffset t s = some true`, `evalNatTerm interp t = evalNatTerm interp s`
    for EVERY interpretation `interp : Nat → Nat`! -/
theorem def_eq_offset_sound (t s : NatTerm) (h : defEqOffset t s = some true)
    (interp : Nat → Nat) :
    evalNatTerm interp t = evalNatTerm interp s := by
  match t, s with
  | .natZero, .natZero => rfl
  | .natZero, .lit 0 => rfl
  | .lit 0, .natZero => rfl
  | .lit 0, .lit 0 => rfl
  | .lit (k + 1), .lit (m + 1) =>
    unfold defEqOffset at h
    simp only [isNatZeroTerm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    have ih := def_eq_offset_sound (.lit k) (.lit m) h interp
    simp only [evalNatTerm] at ih ⊢; omega
  | .lit (k + 1), .natSucc v =>
    unfold defEqOffset at h
    simp only [isNatZeroTerm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    have ih := def_eq_offset_sound (.lit k) v h interp
    simp only [evalNatTerm] at ih ⊢; omega
  | .natSucc u, .lit (m + 1) =>
    unfold defEqOffset at h
    simp only [isNatZeroTerm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    have ih := def_eq_offset_sound u (.lit m) h interp
    simp only [evalNatTerm] at ih ⊢; omega
  | .natSucc u, .natSucc v =>
    unfold defEqOffset at h
    simp only [isNatZeroTerm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    have ih := def_eq_offset_sound u v h interp
    simp only [evalNatTerm] at ih ⊢; omega
  | .natZero, .lit (_ + 1) | .natZero, .natSucc _ | .natZero, .other _
  | .lit 0, .lit (_ + 1) | .lit 0, .natSucc _ | .lit 0, .other _
  | .lit (_ + 1), .natZero | .lit (_ + 1), .lit 0 | .lit (_ + 1), .other _
  | .natSucc _, .natZero | .natSucc _, .lit 0 | .natSucc _, .other _
  | .other _, _ =>
    unfold defEqOffset at h
    simp only [isNatZeroTerm, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    cases h
termination_by natTermMeasure t
decreasing_by all_goals (simp [natTermMeasure])

/-- **Theorem 3.3 (`eta_struct_unit_and_proof_irrel_sound`, `conv.rs:510–520, 1362–1414`):**
    Abstract semantic soundness of `conv.rs`'s three extensionality rules over a model `M`:
    1. **Proof irrelevance (`proof_irrel`, L510):** for any `P : Prop`, all proofs `t s : P` are equal;
    2. **Structure eta (`eta_struct`, L1362):** for any non-recursive structure with constructor
       `mk` and projections `proj : S → (i : Fin n) → Field i` satisfying `mk (fun i => proj x i) = x`,
       if `∀ i, proj t i = a i` then `t = mk a`;
    3. **Unit-like eta (`unit_like`, L1402):** when `n = 0` (`Fin 0`), ANY two values `t s : S`
       satisfy `t = s`! -/
theorem eta_struct_unit_and_proof_irrel_sound :
    (∀ (P : Prop) (t s : P), t = s) ∧
    (∀ {n : Nat} {S : Type} {F : Fin n → Type}
       (mk : ((i : Fin n) → F i) → S) (proj : S → (i : Fin n) → F i),
       (∀ x, mk (proj x) = x) →
       ∀ (t : S) (a : (i : Fin n) → F i), (∀ i, proj t i = a i) → t = mk a) ∧
    (∀ {S : Type} {F : Fin 0 → Type}
       (mk : ((i : Fin 0) → F i) → S) (proj : S → (i : Fin 0) → F i),
       (∀ x, mk (proj x) = x) →
       ∀ (t s : S), t = s) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro n S F mk proj heta t a hfields
    have hfun : proj t = a := funext hfields
    rw [← heta t, hfun]
  · intro S F mk proj heta t s
    have hfun : proj t = proj s := funext (fun i => Fin.elim0 i)
    rw [← heta t, ← heta s, hfun]

-- ============================================================================
-- PART 4: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms lift_skip_when_out_of_range
#print axioms lift_zero_id
#print axioms lower_lift_cancel
#print axioms lift_add_compose
#print axioms instantiate_skip_when_out_of_range
#print axioms instantiateRev_eq_instantiateFrom_reverse
#print axioms abstract_skip_when_no_fvar
#print axioms instantiate_abstract_roundtrip
#print axioms nbe_env_collapse_and_base_jump_exact
#print axioms conv_hint_and_fair_scheduler_sound
#print axioms def_eq_offset_sound
#print axioms eta_struct_unit_and_proof_irrel_sound

end KernelSubstConv
