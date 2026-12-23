@[extern "apart_add"] opaque Apart.add (a : UInt32) : UInt32
@[noinline] def Apart.twice (a : UInt32) : UInt32 := Apart.add (Apart.add a)
