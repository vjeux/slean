import Dep
@[extern "dep_triple"] opaque Across.triple (a : UInt32) : UInt32
@[noinline] def Across.nine (a : UInt32) : UInt32 := Across.triple (Across.triple a)
