import All
import Memory

theorem said : all = expected := by native_decide
theorem saidInMemory :
    Memory.said (flag 4) (order 7) (half 3) ++ Memory.said (flag 3) (order 1) (half 8) = Memory.expected := by
  native_decide
#print axioms said
#print axioms saidInMemory
