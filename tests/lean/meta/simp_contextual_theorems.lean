import Lean
/-! spec 027 FR27: the theorems `simp +contextual` makes of a goal's hypotheses, where the native
`simp` stopped and Lean's goes on. -/
open Lean Meta
set_option linter.unusedVariables false

/-! `no_index` in what the hypothesis rewrites. -/
example (f : Nat → Nat) (q : Nat → Prop) (hq : q 1) : ∀ x, no_index (f x) = 1 → q (f x) := by
  simp +contextual [hq]
example (f g : Nat → Nat) (q : Nat → Prop) (hq : q 1) : ∀ x, f (no_index (g x)) = 1 → q (f (g x)) := by
  simp +contextual [hq]
example (p q : Nat → Prop) (h : ∀ x, p x → q x) : ∀ x, no_index (p x) → q x := by
  simp +contextual [h]

/-! A `let` on both sides: is the hypothesis a permutation? One that is, and one that is not. -/
example (f : Nat → Nat → Nat) (P : Nat → Prop) (hP : P 0) :
    (∀ x y, f x (let z := y; z + x) = f y (let z := x; z + y)) → P 0 := by
  simp +contextual -zeta [hP]
example (f : Nat → Nat → Nat) (g : Nat → Nat → Nat) :
    (∀ x y, f x (let z := y; z + x) = f y (let z := x; z + y)) → g 1 (f 1 (let z := 2; z + 1)) = g 1 (f 1 (let z := 2; z + 1)) := by
  simp +contextual -zeta
example (f : Nat → Nat → Nat) (P : Nat → Prop) (hP : ∀ x, P (f x (let z := 0; z + x))) :
    (∀ x y, f x (let z := y; z + x) = f x (let z := 0; z + x)) → P (f 1 (let z := 2; z + 1)) := by
  simp +contextual -zeta [hP]

/-! `simp` from code, with no set of theorems to add a hypothesis to. -/
run_meta do
  let ty ← Elab.Term.TermElabM.run' do
    Elab.Term.elabTerm (← `(term| (∀ f : Nat → Nat, f 0 = 1 → f 0 = 1))) none
  let ctx ← Simp.mkContext (config := { contextual := true }) (simpTheorems := #[])
  let (r, _) ← simp ty ctx
  logInfo m!"{r.expr}"
