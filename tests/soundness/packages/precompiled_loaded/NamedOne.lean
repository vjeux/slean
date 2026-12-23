/-- `NamedTwo`, of another library, has a function of the same C name. -/
@[export loaded_next] def nextByOne (n : Nat) : Nat := n + 1
@[extern "loaded_next"] opaque callsOne (n : Nat) : Nat
@[noinline] def viaOne (n : Nat) : Nat := callsOne n
/-- Of a library that imports this one. -/
@[extern "loaded_ahead"] opaque callsAhead (n : Nat) : Nat
@[noinline] def viaAhead (n : Nat) : Nat := callsAhead n
