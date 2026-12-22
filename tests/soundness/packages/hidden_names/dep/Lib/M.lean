module
import Lib.Hid
@[noinline] public def answer (n : Nat) : Nat := helper n
@[noinline] public def answers (n : Nat) : List Nat := [inlined n, macroInlined n, specialized (· * 2) n]
@[noinline] public def said (n : Nat) : String := toString (n, ())
