/-! spec 027 FR27: `List.reduceReplicate` makes a list of any length, as Lean's does: a long one is
too deep for what comes after, whose error is Lean's. -/
example (n : Nat) (h : n = 65537) : (List.replicate 65537 0).length = n := by simp [h]
example : List.replicate 3 0 = [0, 0, 0] := by simp only [List.reduceReplicate]
