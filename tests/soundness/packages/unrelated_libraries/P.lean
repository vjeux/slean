module
import P.Hid
@[noinline] public def viaP (n : Nat) : Nat := f n
@[noinline] public def closureP (_ : Unit) : List (Nat → Nat) := [f, fun n => f (n * 2)]
