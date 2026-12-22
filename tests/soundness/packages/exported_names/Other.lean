@[noinline, export same_name] def Other.five (n : UInt32) : UInt32 := n + 5
@[extern "same_name"] def Other.fiveByName (n : UInt32) : UInt32 := n + 5
