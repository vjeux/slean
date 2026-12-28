import Lean
open Lean Meta
/-! spec 027 FR43: what `Meta` knows of a function's arguments (`getFunInfo`) where the function's type is one only by a
unification hint, and that needs an instance. For a constant `realizeValue` works it out, in the environment where the constant was
declared and in a new state: neither a binder's instance nor one that came later is there. (Until Dec 28, 2026 slean took both:
`isDefEq` compared the arguments in another order below a binder, and with a later instance it threw "Unknown constant".) -/
set_option linter.unusedVariables false

class D (n : Nat) where
  val : Nat
def fd (_ _ : Nat) : Int := 0
def gd (_ _ : Nat) : Int := 0
unif_hint [D 5] where
  ⊢ fd 1 3 =?= gd 1 3
attribute [irreducible] fd gd
def zeroI : Int := 0
axiom same : (fd 1 3 ≤ zeroI) = (gd 1 3 ≤ zeroI)
axiom g : Nat → Nat
/-! Each of these is a function's type where there's an instance of `D 5`, and stuck where there's none. -/
abbrev F1 : Type := (Eq.rec (motive := fun _ _ => Type × Type) ({_ : Nat} → Nat → Nat, Nat) same : Type × Type).1
abbrev F2 : Type := (Eq.rec (motive := fun _ _ => Type × Type) ({_ : Nat} → Nat → Int, Nat) same : Type × Type).1
abbrev F3 : Type := (Eq.rec (motive := fun _ _ => Type × Type) ({_ : Nat} → Nat → Bool, Nat) same : Type × Type).1
axiom f0 : {_ : Nat} → Nat → Nat
axiom f1 : F1
axiom f2 : F2
axiom f3 : F3
axiom early : F1

/-- How many arguments of `f` are known, and whether an implicit one is compared last. -/
def ask (f : Name) : MetaM String := do
  let nat := mkConst ``Nat
  let g (e : Expr) := mkApp (mkConst ``g) e
  let m ← mkFreshExprMVar nat
  let one := mkNatLit 1
  let b ← isDefEq (mkApp2 (mkConst f) (g m) (g m)) (mkApp2 (mkConst f) (g (mkApp2 (mkConst ``id [1]) nat one)) (g one))
  let last := !(← instantiateMVars m).isAppOf ``id
  return s!"{(← getFunInfo (mkConst f)).paramInfo.size} {b} {last}"
def below (k : MetaM Unit) : MetaM Unit := withLocalDecl `s .instImplicit (mkApp (mkConst ``D) (mkNatLit 5)) fun _ => k

run_meta logInfo m!"as declared: {← ask ``f0}"
run_meta below do logInfo m!"below an instance: {← ask ``f1}"
run_meta try logInfo m!"then alone: {← ask ``f1}" catch e => logInfo m!"then alone: {e.toMessageData}"
run_meta try logInfo m!"alone: {← ask ``f2}" catch e => logInfo m!"alone: {e.toMessageData}"
run_meta below do logInfo m!"then below: {← ask ``f2}"
run_meta below do logInfo m!"asked for alone: {(← getFunInfo (mkConst ``f3)).paramInfo.size}, then: {← ask ``f3}"

instance i5 : D 5 := ⟨0⟩
axiom late : F1
run_meta logInfo m!"declared before an instance: {← ask ``early}, after it: {← ask ``late}"
example (a : Nat) (h : a = 1) : @early a 2 = @early 1 2 := by rw [h]
example (a : Nat) (h : a = 1) : @early a 2 = @early 1 2 := by simp [h]
example (a : Nat) (h : a = 1) : @early a 2 = @early 1 2 := by simp only [h]
example (a : Nat) (h : a = 1) : @early a 2 = @early 1 2 := by congr
example (a : Nat) (h : a = 1) : @early a 2 = @early 1 2 := by grind
example (a : Nat) (h : a = 1) : @late a 2 = @late 1 2 := by simp [h]
attribute [-instance] i5
run_meta try logInfo m!"without it: {← ask ``late}" catch e => logInfo m!"without it: {e.toMessageData}"
