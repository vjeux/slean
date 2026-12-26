import Lean
/-!
spec 027 FR26: `grind` asks every solver that's registered about each term, in the order in which they were
registered: its own and those that a package brings. The methods of a solver are values, so a package can also put another
function in the place of one of `grind`'s own: one that notes the term and hands it on, one that throws, or none at all.
-/
open Lean Meta Grind
set_option Elab.async false

/-- `x`, noted first. -/
def noting (r : IO.Ref (Array String)) (who : String) (x : Expr → Option Expr → GoalM Unit) (e : Expr) (parent? : Option Expr) : GoalM Unit := do
  r.modify (·.push s!"{who}: {← ppExpr e} in {← parent?.mapM fun p => ppExpr p}")
  x e parent?

/-- Whether `grind` proves `stx`, and what was noted meanwhile. -/
def ask (r : IO.Ref (Array String)) (what : String) (stx : Syntax) (lines := 1000) : MetaM Unit := do
  r.set #[]
  let goal ← Elab.Term.TermElabM.run' (Elab.Term.elabTermAndSynthesize stx none)
  let g ← mkFreshExprMVar goal
  let said ← try
      let res ← Grind.main g.mvarId! (← mkDefaultParams {})
      pure (if res.hasFailed then "fails" else "proves it")
    catch ex => pure s!"throws {← ex.toMessageData.toString}"
  let noted ← r.get
  IO.println s!"{what}, {← ppExpr goal}: {said}, {noted.size} noted"
  for l in noted.toList.take lines do IO.println s!"  {l}"

#eval show MetaM Unit from do
  let r ← IO.mkRef (#[] : Array String)
  let all := [
    ("equalities", ← `(∀ (a b c : Nat) (f : Nat → Nat), a = b + 0 → b = c → f a = f c)),
    ("AC", ← `(∀ (a b c : List Nat), a ++ (b ++ c) = (a ++ b) ++ c)),
    ("integers", ← `(∀ (a b : Int), 2 * a < 2 * b + 1 → a ≤ b)),
    ("ring", ← `(∀ (a b : Int), (a + b) * (a + b) = a * a + 2 * a * b + b * b)),
    ("order", ← `(∀ (α : Type) [LE α] [Std.IsPreorder α] (a b c : α), a ≤ b → b ≤ c → a ≤ c)),
    ("field", ← `(∀ (α : Type) [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] (a b : α), a < b → b < a + 1 → a < a + 1))]
  let each (what : String) (lines := 0) : MetaM Unit := do
    IO.println what
    for (n, s) in all do ask r n s lines
  each "as it is"
  withImporting do
    let ext ← registerSolverExtension (σ := Nat) (return 0)
    ext.setMethods (internalize := noting r s!"{ext.id}" fun _ _ => return ())
  each "with a solver of a package's" 1000
  withImporting do
    AC.acExt.setMethods (internalize := noting r "AC" AC.internalize) (newEq := AC.processNewEq) (newDiseq := AC.processNewDiseq)
      (action := Action.ac) (check := AC.check') (checkInv := AC.checkInvariants)
    Order.orderExt.setMethods (internalize := noting r "order" Order.internalize) (newEq := Order.processNewEq)
    Arith.Linear.linearExt.setMethods (internalize := noting r "linear" Arith.Linear.internalize) (newEq := Arith.Linear.processNewEq)
      (newDiseq := Arith.Linear.processNewDiseq) (action := Action.linarith) (check := Arith.Linear.check)
      (checkInv := Arith.Linear.checkInvariants) (mbtc := Arith.Linear.mbtc)
  each "three of its own noted" 25
  withImporting do
    AC.acExt.setMethods
    Order.orderExt.setMethods (internalize := fun e _ => throwError "nothing about {e}")
  each "one without a method and one that throws"
  withImporting do
    AC.acExt.setMethods (internalize := Order.internalize)
    Order.orderExt.setMethods (internalize := AC.internalize) (newEq := AC.processNewEq) (newDiseq := AC.processNewDiseq)
      (action := Action.ac) (check := AC.check') (checkInv := AC.checkInvariants)
  each "two in each other's place"
