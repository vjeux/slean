module
import Hides
meta import Hides
/-! `Hidden` is here only by its code, which has two functions `Hidden.r._redArg` and one `Hidden.r`. -/
/-- cannot tell which function `Hidden.r._redArg` is: the module `Hidden` declares one -/
#guard_msgs (error, substring := true) in
#eval Hides.callsR 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Hides.callsR 0 = 1 := by native_decide
example : Hides.clear 1 = 2 := by native_decide
