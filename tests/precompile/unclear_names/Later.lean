-- min-lean: 4.36.0 (before it neither stock Lean nor slean loads a precompiled library whose code is compiled after it)
module
public import L.Uses
public import L.Apart
public meta import L.Uses
public meta import L.Apart
/-! What `Inlined` asks of `I`, of modules whose code is compiled after them (`compiler.postponeCompile`): the bodies that
others inline are in a file of their own then. -/

/-- cannot tell which function the precompiled module `L.Uses` uses as `L.low` -/
#guard_msgs (error, substring := true) in #eval L.uses 1
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem wrong : L.uses 1 = 2 := by native_decide

public theorem apart : L.apart 1 = (1001, 2) := by native_decide
