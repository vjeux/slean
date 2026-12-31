import Lean
#eval Lean.loadDynlib "/no-such-directory/lib.so"
theorem loaded : 1 = 1 := rfl
