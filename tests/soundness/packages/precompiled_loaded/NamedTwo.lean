import NamedOne
@[export loaded_next] def nextByTwo (n : Nat) : Nat := n + 500
@[extern "loaded_next"] opaque callsTwo (n : Nat) : Nat
@[noinline] def viaTwo (n : Nat) : Nat := callsTwo n
