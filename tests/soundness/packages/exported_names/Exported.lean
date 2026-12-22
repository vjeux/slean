/-! `same_name` is `Other`'s too. -/
@[noinline, export same_name] def Exported.one (n : UInt32) : UInt32 := n + 1
@[extern "same_name"] def Exported.oneByName (n : UInt32) : UInt32 := n + 1
