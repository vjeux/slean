import Lean
inductive T | leaf | node (l : T)
def T.size : T → Nat | leaf => 0 | node l => l.size + 1
theorem bad1 (t : T) : 0 < t.size := by induction t <;> simp_all [T.size]
theorem bad2 : (T.node .leaf).size = 2 := by simp [T.size]
theorem bad3 : (T.node .leaf).size = 2 := by decide
