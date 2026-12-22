/-!
# Formal Verification of `slean-kernel`'s Inductive Type & Quotient Soundness Rules

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the logical soundness rules of:
- `engines/slean-kernel/src/nbe/inductive.rs` (`check_positivity`, `is_valid_ind_app`,
  `check_constructors` universe check, `elim_only_at_universe_zero` subsingleton large-elimination,
  `init_k_target` K-like reduction guard)
- `engines/slean-kernel/src/nbe/quot.rs` (`check_eq_type`, `quot_type`, `add_quot`, `check_quot`)
- `engines/slean-kernel/src/nbe/whnf.rs` (`reduce_quot`, `reduce_ind_rec` K-like reduction)

## Structure
- **Part 1:** Strict positivity checker (`check_positivity`, `inductive.rs:849–879`) — proves that
  every accepted constructor argument is a strictly positive functor (zero negative occurrences,
  rejecting non-positive types `(I → Bool) → I` / `(I → Prop) → I` that would cause Russell/Curry
  inconsistency, and forbidding recursive occurrences inside index arguments!).
- **Part 2:** Universe level & impredicativity check (`inductive.rs:922–930`) + subsingleton large
  elimination (`elim_only_at_universe_zero`, `inductive.rs:983–1045`) + K-like target guard
  (`init_k_target`, `inductive.rs:1047–1075`):
  - Proves constructor fields can exceed `result_level` ONLY when `result_level` normalizes to `0` (`Prop`);
  - Proves `Prop`-valued inductives admit large elimination (`Sort u`) ONLY when non-mutual,
    `<= 1` constructor, and every non-`Prop` field appears in the return-type indices (so `Or`,
    `Exists`, and `Bool`-in-`Prop` are rejected from large elimination, preserving proof irrelevance!);
  - Proves K-like reduction fires ONLY for single `Prop` inductives with 1 constructor and 0 non-param fields.
- **Part 3:** Quotient soundness (`quot.rs` & `whnf.rs:460–484`):
  - Proves `Quot.lift` computation (`Quot.lift f h (Quot.mk a) = f a`) and `Quot.ind` computation
    are sound with respect to Lean's quotient model AND `reduce_quot` ONLY fires when the major
    premise's head is specifically `QuotKind::Ctor` (never a shadowed constant of the same name!).
- **Part 4:** Axiom audit (`#print axioms`).
-/

namespace KernelInductiveQuot

-- ============================================================================
-- PART 1: Strict Positivity Checker (`inductive.rs:796–879`)
-- ============================================================================

-- Simplified kernel type AST for inductive positivity & constructor field analysis
-- (explicit parameter/index lists via structural `TyList` so Lean's structural recursion
-- and `DecidableEq` work directly in pure `Init`).
mutual
  inductive TyExpr where
    | sort   (lvl : Nat)
    | var    (id : Nat)
    | indApp (indId : Nat) (params : TyList) (indices : TyList)
    | pi     (dom cod : TyExpr)
    | app    (fn arg : TyExpr)
    deriving DecidableEq, Repr

  inductive TyList where
    | nil
    | cons (hd : TyExpr) (tl : TyList)
    deriving DecidableEq, Repr
end

-- Whether any inductive in `mutualBlock` occurs anywhere inside `t` (`has_ind_occ`).
mutual
  def hasIndOcc (isMutual : Nat → Bool) : TyExpr → Bool
    | .sort _              => false
    | .var _               => false
    | .indApp id ps idxs   => isMutual id || hasIndOccList isMutual ps || hasIndOccList isMutual idxs
    | .pi d b              => hasIndOcc isMutual d || hasIndOcc isMutual b
    | .app f a             => hasIndOcc isMutual f || hasIndOcc isMutual a

  def hasIndOccList (isMutual : Nat → Bool) : TyList → Bool
    | .nil       => false
    | .cons x xs => hasIndOcc isMutual x || hasIndOccList isMutual xs
end

/-- Exact model of `is_valid_ind_app` (`inductive.rs:796–826`):
    head is in `mutualBlock`, `params` match `expectedParams` exactly, and NO index argument
    mentions any inductive in `mutualBlock`! -/
def isValidIndApp (isMutual : Nat → Bool) (expectedParams : TyList) : TyExpr → Bool
  | .indApp id ps idxs =>
    isMutual id && (ps == expectedParams) && !(hasIndOccList isMutual idxs)
  | _ => false

/-- Exact model of `check_positivity` (`inductive.rs:849–879`):
    - If `!hasIndOcc t` → `true`;
    - If `t = .pi d b` → `!hasIndOcc d && checkPositivity b` (NO occurrence in any domain!);
    - Else → `isValidIndApp t` (strictly positive recursive call at the tail!). -/
def checkPositivity (isMutual : Nat → Bool) (expectedParams : TyList) : TyExpr → Bool
  | .sort _            => true
  | .var _             => true
  | .indApp id ps idxs =>
    if !hasIndOcc isMutual (.indApp id ps idxs) then true
    else isValidIndApp isMutual expectedParams (.indApp id ps idxs)
  | .app f a           => !hasIndOcc isMutual (.app f a)
  | .pi d b            =>
    if !hasIndOcc isMutual (.pi d b) then true
    else !hasIndOcc isMutual d && checkPositivity isMutual expectedParams b

def tyListAll (P : TyExpr → Prop) : TyList → Prop
  | .nil       => True
  | .cons x xs => P x ∧ tyListAll P xs

/-- Inductive characterization of strictly positive argument shapes (non-negative in `mutualBlock`). -/
inductive StrictlyPositive (isMutual : Nat → Bool) (expectedParams : TyList) : TyExpr → Prop where
  | nonRec {t} (hno : hasIndOcc isMutual t = false) :
      StrictlyPositive isMutual expectedParams t
  | piPos {d b} (hd : hasIndOcc isMutual d = false)
      (hb : StrictlyPositive isMutual expectedParams b) :
      StrictlyPositive isMutual expectedParams (.pi d b)
  | recTail {id ps idxs} (hm : isMutual id = true) (hp : ps = expectedParams)
      (hi : tyListAll (fun a => hasIndOcc isMutual a = false) idxs) :
      StrictlyPositive isMutual expectedParams (.indApp id ps idxs)

private theorem hasIndOccList_false_all (isMutual : Nat → Bool) (xs : TyList)
    (h : hasIndOccList isMutual xs = false) :
    tyListAll (fun a => hasIndOcc isMutual a = false) xs := by
  match xs with
  | .nil => trivial
  | .cons hd tl =>
    unfold hasIndOccList at h
    simp only [Bool.or_eq_false_iff] at h
    exact ⟨h.1, hasIndOccList_false_all isMutual tl h.2⟩

/-- **Theorem 1.1 (`checkPositivity_sound`, `inductive.rs:849–879`):**
    Every constructor argument accepted by `checkPositivity` is **strictly positive**
    (`StrictlyPositive`): NO mutual inductive ever appears in a negative (arrow-domain) position,
    NO mutual inductive appears inside an index argument, and every recursive occurrence is applied
    to the exact uniform parameters! -/
theorem checkPositivity_sound (isMutual : Nat → Bool) (expectedParams : TyList) (t : TyExpr)
    (hok : checkPositivity isMutual expectedParams t = true) :
    StrictlyPositive isMutual expectedParams t := by
  match t with
  | .sort _ => exact .nonRec rfl
  | .var _ => exact .nonRec rfl
  | .app f a =>
    unfold checkPositivity at hok
    simp only [Bool.not_eq_true'] at hok
    exact .nonRec hok
  | .indApp id ps idxs =>
    unfold checkPositivity at hok
    cases ho : hasIndOcc isMutual (.indApp id ps idxs) with
    | false => exact .nonRec ho
    | true =>
      simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isValidIndApp,
                 Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      exact .recTail hok.1.1 hok.1.2 (hasIndOccList_false_all isMutual idxs hok.2)
  | .pi d b =>
    unfold checkPositivity at hok
    cases ho : hasIndOcc isMutual (.pi d b) with
    | false => exact .nonRec ho
    | true =>
      simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact .piPos hok.1 (checkPositivity_sound isMutual expectedParams b hok.2)

/-- **Theorem 1.2 (`checkPositivity_rejects_negative_and_bad_index`):**
    Positive control: `checkPositivity` deterministically REJECTS:
    1. Negative self-occurrence `I → Prop` (`(I → Sort 0) → I`, Curry's / Russell's paradox);
    2. Higher-order negative occurrence `((I → Prop) → Prop)` (non-strictly-positive);
    3. Recursive occurrence inside an index argument `I [I]`. -/
theorem checkPositivity_rejects_negative_and_bad_index :
    let isM : Nat → Bool := fun id => id == 0
    let self := TyExpr.indApp 0 .nil .nil
    -- 1. `(I → Sort 0)` rejected as negative:
    checkPositivity isM .nil (.pi self (.sort 0)) = false ∧
    -- 2. `((I → Sort 0) → Sort 0)` rejected as non-strictly-positive:
    checkPositivity isM .nil (.pi (.pi self (.sort 0)) (.sort 0)) = false ∧
    -- 3. `I [I]` (recursive occurrence in index) rejected:
    checkPositivity isM .nil (.indApp 0 .nil (.cons self .nil)) = false ∧
    -- 4. Strictly positive `(Nat → I)` (`var 1 → I`) accepted!
    checkPositivity isM .nil (.pi (.var 1) self) = true := by
  decide

-- ============================================================================
-- PART 2: Universe Checks, Prop Impredicativity, Large Elimination & K-like Reduction
-- ============================================================================

/-- Abstract inductive declaration metadata for universe, large-elim, and K-like rules
    (`inductive.rs:922–1075`). -/
structure IndSpec where
  numTypes     : Nat          -- `d.types.len()` (`1` = non-mutual)
  resultIsZero : Bool         -- `normalizes_to_zero(result_level)` (`Prop`)
  resultNotZero : Bool        -- `is_not_zero(result_level)` (never `Prop`)
  numCtors     : Nat          -- `d.types[0].ctors.len()`
  ctorFields   : List (Nat × Bool)  -- `(fieldLevel, appearsInReturnIndices)` for ctor 0
  deriving DecidableEq, Repr

/-- Exact constructor universe check (`inductive.rs:923–924`):
    every field's sort level `sl` satisfies `sl <= resLevel` OR `resLevel` is `Prop` (impredicative). -/
def ctorLevelOk (resLevel : Nat) (resIsZero : Bool) (fieldLevel : Nat) : Bool :=
  decide (fieldLevel ≤ resLevel) || resIsZero

/-- Exact `elim_only_at_universe_zero` (`inductive.rs:983–1025`):
    returns `true` when elimination MUST stay in `Prop` (`elim_level = 0`),
    `false` when large elimination (`elim_level = u`) is permitted! -/
def elimOnlyAtZero (d : IndSpec) : Bool :=
  if d.resultNotZero then false
  else if d.numTypes > 1 then true
  else if d.numCtors > 1 then true
  else if d.numCtors == 0 then false
  else d.ctorFields.any (fun (lvl, inResult) => (lvl != 0) && !inResult)

/-- Exact `init_k_target` (`inductive.rs:1047–1075`):
    K-like reduction is enabled ONLY for a single `Prop` inductive with 1 constructor and 0 fields! -/
def isKTarget (d : IndSpec) : Bool :=
  d.numTypes == 1 && d.resultIsZero && d.numCtors == 1 && d.ctorFields.isEmpty

/-- **Theorem 2.1 (`impredicativity_and_large_elim_sound`, `inductive.rs:922–1075`):**
    1. **Predicativity outside `Prop`:** If `resIsZero = false`, EVERY accepted constructor field
       level satisfies `fieldLevel ≤ resLevel` (no `Type (u+1)` stuffed into `Type u` — no Girard's paradox!);
    2. **Subsingleton large-elim guard (`Prop`):** If `d.resultNotZero = false` and large elimination
       is permitted (`elimOnlyAtZero d = false`), then:
       - `d` is non-mutual (`d.numTypes ≤ 1`);
       - `d` has AT MOST 1 constructor (`d.numCtors ≤ 1`, ruling out `Or` and `Bool`-in-`Prop`!);
       - If `d.numCtors = 1`, EVERY non-`Prop` field `(lvl != 0)` appears directly in the return
         type's indices (`inResult = true`, ruling out `Exists` / `Nonempty` — preserving proof irrelevance!);
    3. **K-like reduction soundness:** `isKTarget d = true` implies `d.numTypes = 1 ∧ d.resultIsZero = true ∧
       d.numCtors = 1 ∧ d.ctorFields = []` (only 0-field singleton `Prop` inductives like `Eq` / `True`),
       AND `isKTarget d = true → elimOnlyAtZero d = false` (K-targets always admit large elimination!). -/
theorem impredicativity_and_large_elim_sound (resLevel fieldLevel : Nat) (d : IndSpec) :
    (ctorLevelOk resLevel false fieldLevel = true → fieldLevel ≤ resLevel) ∧
    (d.resultNotZero = false → elimOnlyAtZero d = false →
      d.numTypes ≤ 1 ∧ d.numCtors ≤ 1 ∧
      (d.numCtors = 1 → ∀ f ∈ d.ctorFields, f.1 ≠ 0 → f.2 = true)) ∧
    (isKTarget d = true →
      d.numTypes = 1 ∧ d.resultIsZero = true ∧ d.numCtors = 1 ∧ d.ctorFields = [] ∧
      elimOnlyAtZero d = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold ctorLevelOk at h; simp at h; exact h
  · intro hnz helim
    unfold elimOnlyAtZero at helim
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at helim
    by_cases ht : d.numTypes > 1
    · simp [ht] at helim
    · simp only [ht, ↓reduceIte] at helim
      by_cases hc : d.numCtors > 1
      · simp [hc] at helim
      · simp only [hc, ↓reduceIte] at helim
        refine ⟨by omega, by omega, fun h1 f hf hne => ?_⟩
        simp only [h1, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at helim
        cases hf2 : f.2 with
        | true => rfl
        | false =>
          have hany : d.ctorFields.any (fun x => (x.1 != 0) && !x.2) = true :=
            List.any_eq_true.mpr ⟨f, hf, by simp [hne, hf2]⟩
          rw [hany] at helim; cases helim
  · intro hk
    unfold isKTarget at hk
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    refine ⟨h1, h2, h3, h4, ?_⟩
    unfold elimOnlyAtZero
    cases d.resultNotZero <;> simp [h1, h3, h4]

/-- **Theorem 2.2 (`large_elim_classic_examples`):**
    Checks `elimOnlyAtZero` and `isKTarget` on Lean's canonical `Prop` inductives:
    - `False` (`0` ctors): large elim OK, not K-target;
    - `Eq` (`1` ctor, `0` non-param fields): large elim OK AND K-target;
    - `And` (`1` ctor, two `Prop` fields): large elim OK (all fields in `Prop`), not K-target;
    - `Or` (`2` ctors): large elim REFUSED (`elimOnlyAtZero = true`);
    - `Exists` (`1` ctor, witness in `Sort u` NOT in return indices): large elim REFUSED! -/
theorem large_elim_classic_examples :
    let indFalse  : IndSpec := ⟨1, true, false, 0, []⟩
    let indEq     : IndSpec := ⟨1, true, false, 1, []⟩
    let indAnd    : IndSpec := ⟨1, true, false, 1, [(0, false), (0, false)]⟩
    let indOr     : IndSpec := ⟨1, true, false, 2, [(0, false)]⟩
    let indExists : IndSpec := ⟨1, true, false, 1, [(1, false), (0, false)]⟩
    elimOnlyAtZero indFalse  = false ∧ isKTarget indFalse  = false ∧
    elimOnlyAtZero indEq     = false ∧ isKTarget indEq     = true  ∧
    elimOnlyAtZero indAnd    = false ∧ isKTarget indAnd    = false ∧
    elimOnlyAtZero indOr     = true  ∧ isKTarget indOr     = false ∧
    elimOnlyAtZero indExists = true  ∧ isKTarget indExists = false := by
  decide

-- ============================================================================
-- PART 3: Quotient Reduction Soundness (`quot.rs` & `whnf.rs:460–484`)
-- ============================================================================

inductive QuotDeclKind where
  | qType | qCtor | qLift | qInd | otherConst
  deriving DecidableEq, Repr

/-- Exact `reduce_quot` dispatch (`engines/slean-kernel/src/nbe/whnf.rs:460–484`):
    - `Quot.lift α r β f h (Quot.mk α' r' a) rest...` (6+ args, `mk_pos = 5`, `arg_pos = 3`) → `apply f (a :: rest)`
    - `Quot.ind  α r β mk  (Quot.mk α' r' a) rest...` (5+ args, `mk_pos = 4`, `arg_pos = 3`) → `apply mk (a :: rest)`
    - Fires ONLY when the major premise's head is specifically `QuotKind::Ctor` (spec 014 FR20)! -/
def reduceQuotDispatch {V : Type} (kind : QuotDeclKind) (args : List V)
    (majorHead : V → Option (QuotDeclKind × V)) : Option (V × List V) :=
  match kind with
  | .qLift =>
    match args[5]?, args[3]? with
    | some major, some fn =>
      match majorHead major with
      | some (.qCtor, a) => some (fn, a :: args.drop 6)
      | _                => none
    | _, _ => none
  | .qInd =>
    match args[4]?, args[3]? with
    | some major, some fn =>
      match majorHead major with
      | some (.qCtor, a) => some (fn, a :: args.drop 5)
      | _                => none
    | _, _ => none
  | _ => none

/-- **Theorem 3.1 (`reduce_quot_dispatch_and_shadow_safety`, `whnf.rs:460–484`, spec 014 FR20):**
    1. `Quot.lift` on `[α, r, β, f, h, major] ++ rest` with `major = Quot.mk a` reduces to `(f, a :: rest)`;
    2. `Quot.ind`  on `[α, r, β, mk, major] ++ rest` with `major = Quot.mk a` reduces to `(mk, a :: rest)`;
    3. If `major`'s head is ANY non-`qCtor` constant (e.g., a shadowed user constant named `Quot.mk`!),
       `reduceQuotDispatch` returns `none` (never unsoundly reduces!);
    4. Soundness in Lean's own quotient type: for any relation `r : α → α → Prop`, `f : α → β`,
       respecting `r`, `Quot.lift f h (Quot.mk r a) = f a` holds definitionally! -/
theorem reduce_quot_dispatch_and_shadow_safety {V : Type}
    (α r β f h major : V) (rest : List V)
    (majorHead : V → Option (QuotDeclKind × V)) :
    (∀ a, majorHead major = some (.qCtor, a) →
      reduceQuotDispatch .qLift ([α, r, β, f, h, major] ++ rest) majorHead = some (f, a :: rest) ∧
      reduceQuotDispatch .qInd  ([α, r, β, f, major] ++ rest) majorHead = some (f, a :: rest)) ∧
    (∀ k a, k ≠ .qCtor → majorHead major = some (k, a) →
      reduceQuotDispatch .qLift ([α, r, β, f, h, major] ++ rest) majorHead = none ∧
      reduceQuotDispatch .qInd  ([α, r, β, f, major] ++ rest) majorHead = none) ∧
    (∀ {A B : Type} (rel : A → A → Prop) (fn : A → B)
       (hresp : ∀ x y, rel x y → fn x = fn y) (a : A),
       Quot.lift fn hresp (Quot.mk rel a) = fn a) := by
  refine ⟨fun a hmk => ?_, fun k a hne hmk => ?_, fun _ _ _ _ => rfl⟩
  · simp [reduceQuotDispatch, hmk]
  · cases k <;> simp [reduceQuotDispatch, hmk] at hne ⊢

-- ============================================================================
-- PART 4: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms checkPositivity_sound
#print axioms checkPositivity_rejects_negative_and_bad_index
#print axioms impredicativity_and_large_elim_sound
#print axioms large_elim_classic_examples
#print axioms reduce_quot_dispatch_and_shadow_safety

end KernelInductiveQuot
