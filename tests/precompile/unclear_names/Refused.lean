import R.First
import R.Last
import R.Own
import One

/-- `t` has no value: an error says which name is unclear. -/
macro "refused " t:term : command =>
  `(command| /-- cannot tell which function -/ #guard_msgs (error, substring := true) in #eval $t)

/--
error: cannot tell which function the precompiled module `R.First` uses as `N.f._redArg`: `N.f._redArg` of `P` or `N.f._redArg` of `Q`. Lean's compiler makes such names too: rename the function that has one
-/
#guard_msgs in #eval First.both 0
/--
error: cannot tell which function `One.h._redArg` is: the precompiled module `One` has two of that name. Lean's compiler makes such names too: rename the function that has one
-/
#guard_msgs in #eval One.callsH 0

/-! Whichever the module imports first. -/
refused First.both 0
refused First.byTheorem 0
refused First.byAttribute 0
refused First.byInline 0
refused First.bytes 0
refused First.closesOverObjects 0
refused First.closes 1
refused First.closesOverIt 1
refused First.callsIt 1
refused First.arrays 7
refused First.arraysOfIt 7
refused Last.both 0
refused Last.byTheorem 0
refused Last.byAttribute 0
refused Last.byInline 0
refused Last.bytes 0
refused Last.closesOverObjects 0
refused Last.closes 1
refused Last.closesOverIt 1
refused Last.callsIt 1
refused Last.arrays 7
refused Last.arraysOfIt 7

/-! One of them the module's own. -/
refused Own.callsF 0
refused Own.callsIt 0

/-! Both of one module, called there and here. -/
refused One.callsIt 0
refused One.callsK 0
refused One.closesOverB 0
refused One.h._redArg 0
refused One.b._boxed 0
refused One.app One.b 0

/-! Nothing is proved with one. -/
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
theorem proved : First.both 0 = 1100 := by native_decide

theorem clear : (First.clear 1, Last.clear 1) = ([2, 8, 2], [2, 8, 2]) := by native_decide
theorem inOneModule : (One.callsB 0, One.callsTwice 0) = (1, 1) := by native_decide
