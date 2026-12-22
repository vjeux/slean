import Lean

/-!
spec 027 FR17: a native question reads a constant's `FunInfo` as `realizeValue` keeps it, worked out
in the environment the constant was declared in: `w`'s second argument is a proof there, and any
two proofs are equal, whatever became of `MyProp`'s reducibility since. The output is reference
Lean's.
-/

open Lean Meta

def MyProp := Prop
axiom w (p : MyProp) (h : p) : Nat
axiom w' (p : MyProp) (h : p) : Nat
axiom A : MyProp
axiom h1 : A
axiom h2 : A

def ask (w : Name) : MetaM Unit := do
  let e (h : Name) := mkApp2 (mkConst w) (mkConst ``A) (mkConst h)
  let r ← isDefEq (e ``h1) (e ``h2)
  let i ← getFunInfo (mkConst w)
  logInfo m!"{w}: {r} {i.paramInfo.map (·.isProp)}"

run_meta ask ``w
attribute [irreducible] MyProp
run_meta ask ``w
run_meta ask ``w'

example : w A h1 = w A h2 := rfl
example (f : Nat → Nat) (h : f (w A h1) = 1) : f (w A h2) = 1 := by rw [h]

-- `mkCongrSimpCore?`: a cast along `MyProp` has no motive now, so that argument stays fixed.
example : w' A h1 = w' A h2 := by simp
example (f : Nat → Nat) (h : f (w' A h1) = 1) : f (w' A h2) = 1 := by simp [h]
