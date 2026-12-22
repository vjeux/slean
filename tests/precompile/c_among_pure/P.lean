module
public import Base
import P.Hid
initialize add "P"
@[noinline] public def viaP (n : Nat) : Nat := helper n
@[noinline] public def tickP : BaseIO Nat := tick 10
@[noinline] public def closure (k : Nat) : Nat → Nat := fun n => n * k + atBase.length
@[noinline] public def earlyP (k : Nat) : List String := early k
public def atP : List String := now 14
@[noinline] public def types (n : Nat) : Nat × UInt64 × Float := (many n 2 3.5 4 (· + n), big, half)
@[noinline] public def loop (n : Nat) : Nat := (List.range n).foldl (fun s i => (s + many i 1 1.0 1 (· + s)) % 1009) 0
