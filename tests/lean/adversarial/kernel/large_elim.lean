import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): which inductive types eliminate into every
sort, and with which recursor. Raw inductive declarations (no elaborator) go straight to the
kernel; for each it accepts, the recursor's universe parameters, `k` flag, counts and type are
printed, so a family wrongly given large elimination (which proves `False` from two unequal
proofs), or denied it, or given another recursor, shows. The surface half checks what the
elaborator does with the same facts: K, `Eq.rec` on opaque proofs, `Acc`, and refusals.
-/
open Lean Meta

namespace Adv.Elim

def nat : Expr := .const ``Nat []
def prop : Expr := .sort .zero
def tru : Expr := .const ``True []
def u : Level := .param `u
def c (n : Name) (ls : List Level := []) : Expr := .const n ls
def pi (n : Name) (d b : Expr) (bi := BinderInfo.default) : Expr := .forallE n d b bi

structure Case where
  label : String
  type : Expr
  ctors : List (Name × Expr)
  nparams : Nat := 0
  lps : List Name := []

/-- The name every case declares its type under. -/
def T : Name := `Adv.Elim.Fam

def cases : List Case := [
  { label := "no constructor, Prop", type := prop, ctors := [] },
  { label := "one constructor, no field, Prop", type := prop, ctors := [(`T.mk, c T)] },
  { label := "one constructor, a proof field, Prop", type := prop, ctors := [(`T.mk, pi `h tru (c T))] },
  { label := "one constructor, a data field, Prop", type := prop, ctors := [(`T.mk, pi `n nat (c T))] },
  { label := "two constructors, Prop", type := prop, ctors := [(`T.a, c T), (`T.b, c T)] },
  { label := "a recursive proof field, Prop", type := prop, ctors := [(`T.mk, pi `h (c T) (c T))] },
  { label := "a function into itself, Prop", type := prop,
    ctors := [(`T.mk, pi `f (pi `n nat (c T)) (c T))] },
  { label := "field that is the index, Prop", type := pi `n nat prop,
    ctors := [(`T.mk, pi `n nat (.app (c T) (.bvar 0)))] },
  { label := "field that is not in the index, Prop", type := pi `n nat prop,
    ctors := [(`T.mk, pi `n nat (pi `m nat (.app (c T) (.bvar 1))))] },
  { label := "field under a function in the index, Prop", type := pi `n nat prop,
    ctors := [(`T.mk, pi `n nat (.app (c T) (.app (c ``Nat.succ) (.bvar 0))))] },
  { label := "field twice in the index, Prop", type := pi `n nat (pi `m nat prop),
    ctors := [(`T.mk, pi `n nat (.app (.app (c T) (.bvar 0)) (.bvar 0)))] },
  { label := "constant index, Prop (K)", type := pi `n nat prop,
    ctors := [(`T.mk, .app (c T) (.lit (.natVal 3)))] },
  { label := "Type-valued field in Prop", type := prop,
    ctors := [(`T.mk, pi `α (.sort 1) (c T))] },
  { label := "Prop-valued field in Prop", type := prop, ctors := [(`T.mk, pi `p prop (c T))] },
  { label := "Prop-valued field used as a proof's type", type := prop,
    ctors := [(`T.mk, pi `p prop (pi `h (.bvar 0) (c T)))] },
  { label := "Sort u, one constructor, no field", type := .sort u, ctors := [(`T.mk, c T [u])], lps := [`u] },
  { label := "Sort u, two constructors", type := .sort u, ctors := [(`T.a, c T [u]), (`T.b, c T [u])], lps := [`u] },
  { label := "Sort (max 1 u), two constructors", type := .sort (.max 1 u),
    ctors := [(`T.a, c T [u]), (`T.b, c T [u])], lps := [`u] },
  { label := "Sort (imax 1 u), two constructors", type := .sort (.imax 1 u),
    ctors := [(`T.a, c T [u]), (`T.b, c T [u])], lps := [`u] },
  { label := "Sort (imax u 0), two constructors", type := .sort (.imax u .zero),
    ctors := [(`T.a, c T [u]), (`T.b, c T [u])], lps := [`u] },
  { label := "Sort u, a field in Sort u", type := pi `α (.sort u) (.sort u) .implicit, nparams := 1,
    ctors := [(`T.mk, pi `α (.sort u) (pi `a (.bvar 0) (.app (c T [u]) (.bvar 1))) .implicit)], lps := [`u] },
  { label := "Eq-like, large parameter (K)", type := pi `α (.sort u) (pi `a (.bvar 0) (pi `b (.bvar 1) prop)),
    nparams := 2, lps := [`u],
    ctors := [(`T.refl, pi `α (.sort u) (pi `a (.bvar 0) (mkApp3 (c T [u]) (.bvar 1) (.bvar 0) (.bvar 0))))] },
  { label := "And-like", type := pi `a prop (pi `b prop prop), nparams := 2,
    ctors := [(`T.intro, pi `a prop (pi `b prop (pi `l (.bvar 1) (pi `r (.bvar 1) (mkApp2 (c T) (.bvar 3) (.bvar 2))))))] },
  { label := "Exists-like", type := pi `p (pi `n nat prop) prop, nparams := 1,
    ctors := [(`T.intro, pi `p (pi `n nat prop) (pi `w nat (pi `h (.app (.bvar 1) (.bvar 0)) (.app (c T) (.bvar 2)))))] }]

def run (cs : Case) : MetaM MessageData := do
  let ctors := cs.ctors.map fun (n, t) => ({ name := T ++ n.replacePrefix `T .anonymous, type := t } : Constructor)
  let d := Declaration.inductDecl cs.lps cs.nparams [{ name := T, type := cs.type, ctors }] false
  match (← getEnv).addDeclCore 200000000 512 d none with
  | .error _ => return m!"{cs.label}: rejected"
  | .ok env =>
    let some (.recInfo r) := env.find? (T ++ `rec) | return m!"{cs.label}: no recursor"
    let rules := r.rules.map fun rl => m!"{rl.ctor}/{rl.nfields}: {rl.rhs}"
    return m!"{cs.label}: {r.levelParams} k={r.k} params={r.numParams} motives={r.numMotives} \
      minors={r.numMinors} indices={r.numIndices}\n  {r.type}\n  {rules}"

end Adv.Elim

#eval show MetaM Unit from do
  for cs in Adv.Elim.cases do
    logInfo (← Adv.Elim.run cs)

/-! A mutual block of propositions, each alone large-eliminating: together they eliminate only
into `Prop`. -/

#eval show MetaM Unit from do
  let p := Adv.Elim.prop
  let d := Declaration.inductDecl [] 0
    [{ name := `Adv.MA, type := p, ctors := [{ name := `Adv.MA.mk, type := .const `Adv.MA [] }] },
     { name := `Adv.MB, type := p, ctors := [] }] false
  match (← getEnv).addDeclCore 200000000 512 d none with
  | .error _ => logInfo "rejected"
  | .ok env =>
    for n in [`Adv.MA.rec, `Adv.MB.rec] do
      let some r := env.find? n | throwError "no {n}"
      logInfo m!"{n} {r.levelParams} : {r.type}"

/-! What the elaborator does with them. -/

inductive UniqueProof : Prop where
  | mk (h : True) (h' : True ∧ True)
#check @UniqueProof.rec

/-- K: `Eq.rec` and `T.rec` reduce on any proof of the right type, constructor or not. -/
theorem k_eq (a : Nat) (h : a = a) (y : Fin a) : h ▸ y = y := rfl
theorem k_heq (a : Nat) (h : HEq a a) (P : Nat → Type) (x : P a) :
    (@HEq.rec Nat a (fun _ _ => Nat) 7 Nat a h, x) = (7, x) := rfl
axiom opaqueProof : 1 = 1
theorem k_axiom : (@Eq.rec Nat 1 (fun _ _ => Nat) 5 1 opaqueProof) = 5 := rfl
axiom absurdProof : 1 = 2
theorem k_not (h : 1 = 2) : (@Eq.rec Nat 1 (fun _ _ => Nat) 5 2 h) = 5 := by cases h

/-- Not K, but structures: `And.rec` and `UniqueProof.rec` on a variable take its projections. -/
example (h : True ∧ True) : And.rec (motive := fun _ => Nat) (fun _ _ => 5) h = 5 := rfl
example (h : UniqueProof) : UniqueProof.rec (motive := fun _ => Nat) (fun _ _ => 5) h = 5 := rfl

/-- One that is no structure is stuck. -/
inductive TwoProofs (p : Prop) : Prop where
  | mk (h : p → TwoProofs p) (h' : p)
example (h : TwoProofs True) : TwoProofs.rec (motive := fun _ => 5 = 5) (fun _ _ _ => rfl) h = rfl := rfl
/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (r : Nat → Nat → Prop) (h : Acc r 0) : Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 5) h = 5 := rfl

/-- `Acc` eliminates into every sort, its proof field recursive. -/
noncomputable def accSize {r : Nat → Nat → Prop} (n : Nat) (h : Acc r n) (f : (y : Nat) → r y n → Nat) : Nat :=
  Acc.rec (motive := fun n _ => ((y : Nat) → r y n → Nat) → Nat) (fun _ _ _ f => f 0 = f 0 |> fun _ => 3) h f

example (n : Nat) (h : Acc (· < ·) n) (f) : accSize n h f = 3 := by cases h; rfl

/-- error: Tactic `induction` failed: recursor `Or.casesOn` can only eliminate into `Prop` -/
#guard_msgs (substring := true) in
/-- Out of an `Or`, no data. -/
def orToBool (p q : Prop) (h : p ∨ q) : Bool :=
  match h with
  | .inl _ => true
  | .inr _ => false

#print axioms k_eq
#print axioms k_axiom
#print axioms k_not
