module
/-! Definitions under the names that a function of `Cee` and one of its C code have in C. -/
@[noinline, export cee_inc] public def takesC (a : UInt32) : UInt32 := a + 1000
@[noinline, export lp_cee_viaCee] public def takesLean (a : UInt32) : UInt32 := a + 5000
