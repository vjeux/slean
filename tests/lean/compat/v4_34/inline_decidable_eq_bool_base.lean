/-!
spec 036 FR5 Layer 2 (v4.33, v4.34): LCNF's base-phase simplifier inlines `instDecidableEqBool`
although it is an instance (the `Decidable` exception in v4.33/v4.34's
`Lean/Compiler/LCNF/Simp/InlineCandidate.lean`; from v4.35 the instance is `[macro_inline]`),
so the saved base declaration matches on a `Bool`, not on `Decidable`. Byte-identical against
stock v4.34.1; before the fix slean kept `instDecidableEqBool _x.2 _x.3` and its
`Decidable.isFalse`/`isTrue` cases until the mono phase.
-/

set_option trace.Compiler.saveBase true in
def eqBoolBase (a b : Nat) : Bool := if (decide (a = b)) = true then false else true

set_option trace.Compiler.saveBase true in
def unlessEqSize (xs : Array Nat) (n : Nat) : Bool := Id.run do
  unless xs.size == n do return false
  return true
