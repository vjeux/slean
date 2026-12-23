module
import I.Other
/-- What it calls stays here: this is too large to be inlined, and nothing else of it is for others. -/
@[noinline] public def I.hides (n : Nat) : Nat := I.low n
