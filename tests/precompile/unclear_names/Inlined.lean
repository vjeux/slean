module
public import I.First
public import I.Last
public import I.Own
public import I.Clear
public import I.Apart
public meta import I.First
public meta import I.Last
public meta import I.Own
public meta import I.Clear
public meta import I.Apart
/-! A module's code may have the name of a function that it doesn't see: what is inlined into it brings the name, and no
attribute need have it. Where the module has another function of that name, or imports one, it can't be told. -/

/-- error: cannot tell which function the precompiled module `I.First` uses as `I.low`: `I.low` of `I.Low` or `I.low` of `I.Other`. Lean's compiler makes such names too: rename the function that has one -/
#guard_msgs in #eval I.First.byTheorem 1
/-- `t` has no value: an error says which name is unclear. -/
macro "refused " t:term : command =>
  `(command| /-- cannot tell which function -/ #guard_msgs (error, substring := true) in #eval $t)
refused I.First.byTheorem 1
refused I.First.byAttribute 1
refused I.Last.byTheorem 1
refused I.Last.byAttribute 1
refused I.Own.byTheorem 1
refused I.Own.byAttribute 1

/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem wrong : I.First.byTheorem 1 = 2 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem wrong' : I.Own.byAttribute 1 = 2 := by native_decide

/-! One function of the name. -/
public theorem clear : (I.Clear.byTheorem 1, I.Clear.byAttribute 1) = (1001, 1001) := by native_decide

/-! Two, of which the module sees one and nothing can have brought the other. -/
public theorem apart : I.apart 1 = (1001, 2) := by native_decide
