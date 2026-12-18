/-!
spec 020 FR10: the native search's memo of `getUnify`'s candidates for a goal with metavariables
(`D Foo ?β`, its out-parameter a new metavariable each time) is keyed by the goal with each
metavariable as the star it reads as, and holds only while the unfolding decisions it rests on
do. Inside the section `Foo` unfolds, the goal reads as `D Nat ?β`, and the candidates found
before it no longer hold: Lean answers `instDNatBool` there and `instDFooString` outside.
Positive control: with the memo kept across the attribute change, the section's resolution
answers `instDFooString`.
-/

class D (α : Type) (β : outParam Type) where
  get : α → β

instance : D Nat Bool := ⟨fun _ => true⟩

def Foo := Nat

instance : D Foo String := ⟨fun _ => "foo"⟩

#synth D Foo _

#synth D Foo _

example : D.get (show Foo from (0 : Nat)) = "foo" := rfl

section
set_option allowUnsafeReducibility true
attribute [local reducible] Foo

#synth D Foo _

example : D.get (show Foo from (0 : Nat)) = true := rfl
end

#synth D Foo _

example : D.get (show Foo from (0 : Nat)) = "foo" := rfl
