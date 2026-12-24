module
meta import Compiled
#guard compiled 1 == 1001
theorem right : compiled 1 = 1001 := by native_decide
/-! The module names `deep` itself, and one that it imports has a body which names the other function: another compiler
could have put that one's name there. -/
/-- cannot tell which function the module `Compiled` uses as `deep` -/
#guard_msgs (error, substring := true) in
#eval namesIt 1
