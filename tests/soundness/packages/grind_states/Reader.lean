import Lean

open Lean Meta

@[extern "grind_states_read"]
opaque readFields (r : @& IO.Ref Grind.Goal) : BaseIO (Array Nat)

@[extern "grind_states_write"]
opaque writeGoal (r : @& IO.Ref Grind.Goal) (goal : Grind.Goal) : BaseIO Unit
