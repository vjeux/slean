/-! Instances that answer with ever larger terms (spec 001 FR5): each answer for `Cat ?C` gives the next,
`Cat (Based.obj ?x)` for a `?x : Based C`, which names the one before twice. Lean ends the search by its heartbeats:
every round makes the whole answer anew (`abstractMVars`) and pays for each node of it, a shared one each time it
occurs. Where those nodes weren't counted no limit ended the search, in two proofs of Left to Solve. -/
class Cat (C : Type) where
  id : C → C
structure Based (S : Type) [Cat S] where
  obj : Type
  [cat : Cat obj]
instance : Cat Unit := ⟨id⟩
instance (S : Type) [Cat S] (x : Based S) : Cat x.obj := x.cat
class Bad (C : Type)
class Goal (n : Nat)
set_option synthInstance.checkSynthOrder false in
instance (C : Type) [Cat C] [Bad C] : Goal 0 := ⟨⟩
example : Goal 0 := inferInstance
example : Goal 0 := by
  first
  | infer_instance
  | exact ⟨⟩
