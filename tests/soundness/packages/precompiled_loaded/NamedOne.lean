/-- `NamedTwo`, of another library, has a function of the same C name. -/
@[export loaded_next] def nextByOne (n : Nat) : Nat := n + 1
@[extern "loaded_next"] opaque callsOne (n : Nat) : Nat
@[noinline] def viaOne (n : Nat) : Nat := callsOne n
