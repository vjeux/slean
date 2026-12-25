/-- What an action is given, kept as a value: only `initialize` gets hold of one. -/
initialize world : ST.Internal.Void IO.RealWorld ← fun w => .ok w w
