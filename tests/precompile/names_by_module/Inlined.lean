module
public import In.First
public import In.Last
public import In.Own
public import In.Clear
public import In.Apart
public import In.Runs
public meta import In.First
public meta import In.Last
public meta import In.Own
public meta import In.Clear
public meta import In.Apart
public meta import In.Runs
/-! What is inlined into a module's code brings the names of functions that the module doesn't have. Where it has another
one of that name, or imports one, it can't be told which is meant. -/

/-- error: cannot tell which function the module `In.First` uses as `In.low`: `In.low` of `In.Other` or `In.low` of `In.Low`. Lean's compiler makes such names too: rename the function that has one -/
#guard_msgs in #eval In.First.byTheorem 1
/-- `t` has no value: an error says which name is unclear. -/
macro "refused " t:term : command =>
  `(command| /-- cannot tell which function -/ #guard_msgs (error, substring := true) in #eval $t)
refused In.First.byTheorem 1
refused In.First.byAttribute 1
refused In.Last.byTheorem 1
refused In.Last.byAttribute 1
refused In.Own.byTheorem 1
refused In.Own.byAttribute 1
refused In.First.often 30000

/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem wrong : In.First.byTheorem 1 = 2 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem wrong' : In.Own.byAttribute 1 = 2 := by native_decide

/-! One function of the name. -/
public theorem clear : (In.Clear.byTheorem 1, In.Clear.byAttribute 1) = (1001, 1001) := by native_decide

/-! Two, of which the module has one and nothing can have brought the other. -/
public theorem apart : In.apart 1 = (1001, 2) := by native_decide
public theorem besideWhatRuns : In.besideWhatRuns 1 = 1001 := by native_decide
#guard In.atCompileTime 1 == 2
