module
public import H.Own
public meta import H.Own
/-! A module's code may have the name of a function that it does not see: `implemented_by` puts it there. -/
/-- cannot tell which function the precompiled module `H.Own` uses as `H.helper._redArg`: `H.helper._redArg` of `H.Low` or `H.helper._redArg` of `H.Own`. -/
#guard_msgs (error, substring := true) in
public theorem wrong : H.callsOpenly 5 = 125 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem right : H.callsOpenly 5 = 16 := by native_decide
