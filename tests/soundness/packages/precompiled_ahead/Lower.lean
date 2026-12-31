/-- Of a library that imports this one. -/
@[extern "loaded_ahead"] opaque callsAhead (n : Nat) : Nat
@[noinline] def viaAhead (n : Nat) : Nat := callsAhead n
