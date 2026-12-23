module
@[extern "behind_inc"] public opaque incBehind (a : UInt32) : UInt32
@[noinline] public def viaBehind (a : UInt32) : UInt32 := incBehind a
