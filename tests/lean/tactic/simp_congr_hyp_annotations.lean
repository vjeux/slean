import Lean
set_option Elab.async false
open Lean Meta

/-!
spec 001 FR3, spec 004 FR9: `simp`'s `processCongrHypothesis` opens a congruence hypothesis with
`forallTelescopeReducing`, which keeps annotations (`cleanupAnnotations := false`), so the
function it builds for the right-hand side keeps the bound variable's annotated type, here the
`borrowed` annotation of `@& Nat`. A port that cleaned the annotations rebuilt it with `Nat`, and
a Mathlib proof term in .olean.private differed.
-/

structure MySet (α : Type) where
  p : α → Prop

def MySet.filter (s : MySet α) (q : α → Prop) : MySet α := ⟨fun a => s.p a ∧ q a⟩

@[congr] theorem MySet.filter_congr {s : MySet α} {p q : α → Prop} (h : ∀ x, p x = q x) :
    s.filter p = s.filter q := by
  have : p = q := funext h
  subst this; rfl

theorem t (s : MySet (@& Nat)) : s.filter (fun k => k + 0 = 0) = s.filter (fun k => k = 0) := by
  simp

#eval show MetaM Unit from do
  match ← getConstInfo ``t with
  | .thmInfo v => logInfo m!"{toString v.value}"
  | _ => logInfo "not a theorem"
