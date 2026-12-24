module
import In.Other
/-- What it calls stays here: this isn't inlined, and nothing else of it is for others. -/
@[noinline] public def In.hides (n : Nat) : Nat := In.low n
