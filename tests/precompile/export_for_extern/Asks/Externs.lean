@[extern "answers_add"] opaque Asks.add (a : UInt32) : UInt32
@[noinline] def Asks.twice (a : UInt32) : UInt32 := Asks.add (Asks.add a)
