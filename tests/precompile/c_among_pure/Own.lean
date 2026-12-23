module
/-! A shared library, for its extern: `cee_dec` is a definition of its own, and a C function of `Cee`'s. -/
@[noinline, export cee_dec] public def decLean (a : UInt32) : UInt32 := a + 3000
@[extern "cee_dec"] public opaque decOwn (a : UInt32) : UInt32
@[noinline] public def viaOwn (a : UInt32) : UInt32 := decOwn a
