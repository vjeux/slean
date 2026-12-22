import Lib
/-! Compiles `Lib.often` just in time, in a file where no name is taken. -/
theorem often : Lib.often 100000 = 350000 := by native_decide
