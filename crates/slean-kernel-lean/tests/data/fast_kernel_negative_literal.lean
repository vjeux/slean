import Lean

/-! A natural number literal holding a negative number (an `Int` cast to `Nat` by `unsafeCast`,
lake's tests/challenge-olean-issue): the reference kernel computes with it as the runtime does,
so a check whose terms hold one is the reference's, not the fast kernel's (spec 014 FR15). -/

open Lean

unsafe def badNatUnsafe : Nat := unsafeCast (-4294967296 : Int)

@[implemented_by badNatUnsafe] opaque badNatVal : Nat

run_elab
  addDecl <| .defnDecl {
    name        := .str .anonymous "badNat"
    levelParams := []
    type        := .const ``Nat []
    value       := .lit <| .natVal badNatVal
    hints       := .opaque
    safety      := .safe
  }

theorem boom : False := by
  have truly_marvelous_0 : ¬badNat ≤ 9223372036854775807 := by decide
  have truly_marvelous_1 : ¬9223372036854775807 < badNat := by decide
  omega
