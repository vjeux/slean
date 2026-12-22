/-! `getpagesize` is the C library's too, and `same_name` is `Other`'s. -/
@[noinline, export getpagesize] def Exported.page (n : UInt32) : UInt32 := n + 2
@[extern "getpagesize"] def Exported.pageByName (n : UInt32) : UInt32 := n + 2
@[noinline] def Exported.here (n : UInt32) : UInt32 := Exported.pageByName n
@[noinline, export same_name] def Exported.one (n : UInt32) : UInt32 := n + 1
@[extern "same_name"] def Exported.oneByName (n : UInt32) : UInt32 := n + 1
