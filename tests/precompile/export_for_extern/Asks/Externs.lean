/-! What the definition says is not what `Answers` exports under the name. -/
@[extern "answers_add"] def Asks.add (a : UInt32) : UInt32 := a + 1
@[noinline] def Asks.twice (a : UInt32) : UInt32 := Asks.add (Asks.add a)
