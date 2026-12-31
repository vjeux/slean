import Std.Tactic.BVDecide
theorem t (x y : BitVec 8) (h : x &&& y = 0xff#8) : x = 0xff#8 := by bv_decide
theorem wrong (x y : BitVec 8) : x &&& y = x := by bv_decide
