import Lean
inductive T | leaf | node (l r : T)
def T.size : T → Nat | leaf => 1 | node l r => l.size + r.size
instance : SizeOf T := ⟨T.size⟩
theorem s1 (t : T) : 0 < t.size := by induction t <;> simp_all [T.size] <;> omega
theorem s2 : T.leaf ≠ T.node .leaf .leaf := by simp
theorem s3 (a b c d) (h : T.node a b = T.node c d) : a = c := by cases h; rfl
