module
/-! Definitions under the names that a function of `Cee`, one of its C code and its initializer have in C. -/
@[noinline, export cee_inc] public def takesC (a : UInt32) : UInt32 := a + 1000
@[noinline, export lp_cee_viaCee] public def takesLean (a : UInt32) : UInt32 := a + 5000
@[noinline, export initialize_cee_Cee] public def takesInit (a : UInt32) : UInt32 := a + 9000
