module
public import In.Small
import In.Other
@[expose, noinline] public def In.First.byTheorem (n : Nat) : Nat := In.small n
@[expose, noinline] public def In.First.byAttribute (n : Nat) : Nat := In.smallToo n
/-- Runs often enough to be compiled. -/
@[noinline] public def In.First.often (n : Nat) : Nat := (List.range n).foldl (fun s i => (s + In.small i) % 1009) 0
