import Solver
open Lean Meta Elab Tactic

/-! What the callbacks of an imported solver extension saw of the goals, while `grind` solved these, one after
the other. -/

set_option Elab.async false

elab "saw" : tactic => do
  let name := (← Term.getDeclName?).getD `goals ++ Name.mkSimple (String.ofList ((toString (← seen.get)).toList.map fun c =>
    Char.ofNat (c.toNat - '0'.toNat + 'a'.toNat)))
  addDecl <| .axiomDecl { name, levelParams := [], type := mkConst ``True, isUnsafe := false }
  let mvarId ← (← getMainGoal).assert `s (mkConst ``True) (mkConst name)
  replaceMainGoal [(← mvarId.intro1P).2]

theorem congruence (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c := by
  have := show f b = c by grind
  saw
  exact (And.intro s this).right

theorem splits (p q r : Prop) (a b : Nat) (f : Nat → Nat) (h : p ∨ q ∨ r) (h1 : p → a = b) (h2 : q → f a + 1 = f b + 1)
    (h3 : ¬ r) :
    f a = f b := by
  have := show f a = f b by grind
  saw
  exact (And.intro s this).right

theorem instances (f : Nat → Nat) (h : ∀ x, f (f x) = f x) (a b : Nat) (h' : f a = b) : f (f (f a)) = f b := by
  have := show f (f (f a)) = f b by grind
  saw
  exact (And.intro s this).right

theorem left (a b : Nat) (f : Nat → Nat) : f a = f b ∨ a = a := by
  have : f a = f b ∨ a = a := by first | (have : f a = f b := by grind); exact .inl this | exact .inr rfl
  saw
  exact (And.intro s this).right

#print axioms congruence
#print axioms splits
#print axioms instances
#print axioms left
