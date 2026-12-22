import Lean

/-!
From v4.37.0 on, `Meta` and `simp` ask `checkShiftLeft` (src/Lean/Util/SafeExponentiation.lean) before they compute
`a <<< n`, as they ask `checkExponent` before a power: `n` above `shiftLeft.threshold` is refused with a warning, but
for `0 <<< n`. Before, they computed every shift.
-/

open Lean Meta Elab Command Term

/-- What `simp` makes of `term` with the literals' simprocs, a large number by its size, and what it warns of. -/
def ask (what : String) (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← term
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let before ← Core.getMessageLog
  let ctx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp term ctx #[← Simp.getSimprocs]
  let after ← Core.getMessageLog
  Core.setMessageLog before
  let answer := match r.expr.nat? with
    | some n => if n < 1000 then toString n else s!"a number of {n.log2 + 1} bits"
    | none => if r.expr == term then "left as it is" else "something else"
  IO.println s!"{what}: {answer}"
  for msg in after.toList.drop before.toList.length do
    IO.println s!"  {← msg.data.toString}"

#eval ask "1 <<< 3" (do elabTerm (← `((1 <<< 3 : Nat))) none)
#eval ask "1 <<< 65536" (do elabTerm (← `((1 <<< 65536 : Nat))) none)
#eval ask "1 <<< 65537" (do elabTerm (← `((1 <<< 65537 : Nat))) none)
#eval ask "0 <<< 65537" (do elabTerm (← `((0 <<< 65537 : Nat))) none)
#eval ask "2 ^ 257" (do elabTerm (← `((2 ^ 257 : Nat))) none)
set_option exponentiation.threshold 300 in
#eval ask "2 ^ 257 with a higher threshold" (do elabTerm (← `((2 ^ 257 : Nat))) none)
