import Lean
open Lean Meta

/-! RecursorInfo's accessors (numParams, numIndices, motivePos, firstIndexPos, isMinor,
numMinors), getMajorPos? and the `recursor` attribute's parameter parser against Lean: the
standard recursors of plain and indexed inductives, a user recursor tagged `[recursor n]`, and
the attribute's two errors. -/

theorem myNatRec {motive : Nat → Prop} (n : Nat) (z : motive 0) (s : ∀ n, motive n → motive (n + 1)) : motive n :=
  Nat.rec z s n

attribute [recursor 2] myNatRec

def showInfo (n : Name) : MetaM Unit := do
  let info ← mkRecursorInfo n
  let minors := (List.range info.numArgs).filter info.isMinor
  IO.println s!"{n}: params={info.numParams} indices={info.numIndices} motive={info.motivePos} firstIndex={info.firstIndexPos} minors={info.numMinors} isMinor={minors} majorPos?={getMajorPos? (← getEnv) n}"

#eval show MetaM Unit from do
  showInfo ``Nat.rec
  showInfo ``List.rec
  showInfo ``Eq.rec
  showInfo ``Vector.rec
  showInfo ``Fin.rec
  showInfo ``myNatRec

/-- error: major premise position must be greater than zero -/
#guard_msgs in
attribute [recursor 0] myNatRec
