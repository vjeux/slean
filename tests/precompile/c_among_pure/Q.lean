module
public import Cee
public import P
import Q.Hid
@[noinline] public def viaQ (n : Nat) : Nat := helper n
@[noinline] public def all (n : Nat) : Nat := twice (apply (closure 3)) n + (funs ()).foldl (fun s f => s + f n) 0
@[noinline] public def ticks : BaseIO (List Nat) := return [← tickP, ← tickCee, ← tick 100]
@[noinline] public def ofC (a : UInt32) : List UInt32 := [inc a, viaCee a, inlined a] ++ [a].map inc
@[noinline] public def mixed (a : UInt8) : Float := mix a 0.5 2 3
