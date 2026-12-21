-- #24 / D3: And.rec on opaque Prop major must be rejected identically to stock Lean & leanchecker
noncomputable def f (h : True ∧ True) : Nat :=
  And.rec (fun _ _ => 42) h

theorem h0 : True ∧ True := Classical.choice ⟨⟨True.intro, True.intro⟩⟩
theorem t : f h0 = 42 := by decide +kernel
#print axioms t
