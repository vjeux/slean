module
import In.Low
public meta import In.Hides
/-! A `meta` import brings what is run, `In.Other`'s `In.low` with it, and no name for the module's own code. -/
@[noinline] public meta def In.atCompileTime (n : Nat) : Nat := In.hides n
@[noinline] public def In.besideWhatRuns (n : Nat) : Nat := In.low n
