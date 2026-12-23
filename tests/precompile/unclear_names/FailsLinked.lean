-- `J.helper` of the module `J.Low` by its name in C, `lp_unclear__names_J_helper`, and gets the function that
module
public import J.Uses
public import I.Clear
public meta import J.Uses
/-! A linked library beside one in memory: `J.Uses` calls the first `J.helper` that the process has, which is `J.Other`'s. -/
public theorem wrong : J.callsOpenly 5 = 125 := by native_decide
