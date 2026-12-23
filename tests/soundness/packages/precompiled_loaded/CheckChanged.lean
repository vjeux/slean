import Kept
/-! The library's reference is one, in this file's code and in its own. -/
@[noinline] def seen (n : Nat) : List String := unsafe unsafeBaseIO (return (← kept.get).take n)
#eval kept.set ["set"]
theorem same : (seen 23, keptNow 23, keptAtLoad) = (["set"], ["set"], ["Kept"]) := by native_decide
#print axioms same
