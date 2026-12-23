import Lean
/-! spec 027 FR27: while the native `simp` proves a hypothesis of a theorem it tries for another
theorem's hypothesis, a simproc Lean's code runs may be given the outer theorem's metavariables: they
go over at their own depth, where the simproc cannot assign them. -/
open Lean Meta Simp
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
opaque p : Nat → Prop
opaque q : Nat → Nat → Prop
opaque s : Nat → Prop
theorem outer (x y : Nat) (h : q x y) : p x = True := sorry

/-! The library's own simprocs: `l[y]?` with `y` the outer theorem's. -/
theorem lookup (x y : Nat) (l : Array Nat) (h : l[y]? = some y) : q x y = True := sorry
example (hp : p 0) : p 1 ∨ p 0 := by simp [outer, lookup, hp]

/-- Tries to assign the metavariables it is given. -/
simproc_decl probe (s _) := fun e => do
  logInfo m!"{← isDefEq e.appArg! (mkNatLit 3)}"
  return .continue
theorem inner (x y : Nat) (h : s y) : q x y = True := sorry
example (hp : p 0) (h : s 3) : p 1 ∨ p 0 := by simp [outer, inner, hp, probe]
theorem alone (x y : Nat) (h : s y) : p x = True := sorry
example (h : s 3) : p 1 := by simp [alone, h, probe]

/-! Universe metavariables too. -/
opaque Q.{u} : Type u → Prop
opaque S.{u} : Type u → Prop
theorem outer'.{u} (x : Nat) (α : Type u) (h : Q α) : p x = True := sorry
theorem inner'.{u} (α : Type u) (h : S α) : Q α = True := sorry
simproc_decl probe' (S _) := fun e => do
  logInfo m!"{← isDefEq e.appArg! (mkConst ``Nat)}"
  return .continue
example (hp : p 0) : p 1 ∨ p 0 := by simp [outer', inner', hp, probe']
