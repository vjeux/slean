import Exported
@[extern "getpagesize"] def Calls.pageByName (n : UInt32) : UInt32 := n + 2
@[noinline] def Calls.there (n : UInt32) : UInt32 := Calls.pageByName n
