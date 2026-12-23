module
public import Cee
/-- What `Cee`'s C code calls. -/
@[export ahead] public def ahead (a : UInt32) : UInt32 := a + 7
@[noinline] public def callsDown (a : UInt32) : UInt32 := callsAhead a + inc a
