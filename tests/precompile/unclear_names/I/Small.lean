module
public import I.Slow
public import I.ByAttribute
import I.Same
import I.Fast
/-! Small enough to be inlined wherever they are called: what is inlined then calls `I.low`, which no importer sees. -/
@[expose] public def I.small (n : Nat) : Nat := I.slow n
@[expose] public def I.smallToo (n : Nat) : Nat := I.byAttribute n
