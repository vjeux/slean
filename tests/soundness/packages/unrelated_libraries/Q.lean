module
import Q.Hid
@[noinline] public def viaQ (n : Nat) : Nat := f n
@[noinline] public def closureQ (_ : Unit) : List (Nat → Nat) := [f, fun n => f (n * 2)]
