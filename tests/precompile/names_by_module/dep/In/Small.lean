module
public import In.Slow
public import In.ByAttribute
import In.Same
import In.Fast
/-! Small enough to be inlined wherever they are called: what is inlined then calls `In.low`, which no importer has. -/
@[expose] public def In.small (n : Nat) : Nat := In.slow n
@[expose] public def In.smallToo (n : Nat) : Nat := In.byAttribute n
