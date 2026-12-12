import Lean
open Lean Meta DiscrTree

/-! DiscrTree's `Hashable Key` instance (through `evalConst`, so its object runs) against Lean:
each key constructor hashes as `Key.hash`. -/

unsafe def test : CoreM Unit := do
  let inst ← IO.ofExcept <| (← getEnv).evalConst (Hashable Key) (← getOptions) ``instHashableKey
  let keys : List Key := [.const ``Nat.add 2, .fvar ⟨`x⟩ 0, .lit (.natVal 3), .lit (.strVal "s"), .star, .other, .arrow, .proj ``Prod 1 0]
  IO.println (keys.map fun k => inst.hash k == k.hash)

#eval test
