import Lean
open Lean Meta

/-! getRatValue? against Lean: Rat numerals, negated numerals, a numeral divided by a natural
literal (normalized), a negated numerator, and non-literals. -/

def showRat (e : Expr) : MetaM Unit := do
  IO.println s!"{← ppExpr e}: {repr (← getRatValue? e)}"

#eval show MetaM Unit from do
  let three ← mkNumeral (mkConst ``Rat) 3
  let six ← mkNumeral (mkConst ``Rat) 6
  let four ← mkNumeral (mkConst ``Rat) 4
  showRat three
  showRat (← mkAppM ``Neg.neg #[three])
  showRat (← mkAppM ``HDiv.hDiv #[six, four])
  showRat (← mkAppM ``HDiv.hDiv #[← mkAppM ``Neg.neg #[six], four])
  showRat (← mkAppM ``HDiv.hDiv #[six, ← mkAppM ``Neg.neg #[four]])
  showRat (mkNatLit 3)
