import Lean
/-! Who sets a solver's `internalize`, and to what: `grind`'s own function by its name, by a lambda, by a definition, from a list, with an argument given, one
solver's by another extension, one that throws at the third term, one that reads and writes the goal. -/
open Lean Meta Grind
set_option Elab.async false

def ask (what : String) (stx : Syntax) : MetaM Unit := do
  let goal ← Elab.Term.TermElabM.run' (Elab.Term.elabTermAndSynthesize stx none)
  let g ← mkFreshExprMVar goal
  let said ← try
      let res ← Grind.main g.mvarId! (← mkDefaultParams {})
      if res.hasFailed then pure s!"fails\n{← (← res.toMessageData).toString}" else pure s!"proves it by\n{← ppExpr (← instantiateMVars g)}"
    catch ex => pure s!"throws {(← ex.toMessageData.toString)}"
  IO.println s!"{what}, {← ppExpr goal}: {said}"

def all : MetaM (List (String × Syntax)) := return [
  ("equalities", ← `(∀ (a b c : Nat) (f : Nat → Nat), a = b + 0 → b = c → f a = f c)),
  ("AC", ← `(∀ (a b c d : List Nat), a ++ (b ++ c) = d → (a ++ b) ++ c = d)),
  ("AC, wrong", ← `(∀ (a b c d : List Nat), a ++ (b ++ c) = d → (b ++ a) ++ c = d)),
  ("integers", ← `(∀ (a b : Int), 2 * a < 2 * b + 1 → a ≤ b)),
  ("integers, wrong", ← `(∀ (a b : Int), 2 * a < 2 * b + 1 → a < b)),
  ("ring", ← `(∀ (a b : Int), (a + b) * (a + b) = a * a + 2 * a * b + b * b)),
  ("order", ← `(∀ (α : Type) [LE α] [Std.IsPreorder α] (a b c : α), a ≤ b → b ≤ c → a ≤ c)),
  ("field", ← `(∀ (α : Type) [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] (a b : α), a < b → b < a + 1 → a < a + 1))]
def each (what : String) : MetaM Unit := do IO.println s!"== {what}"; for (n, s) in ← all do ask n s

def acAgain : Expr → Option Expr → GoalM Unit := AC.internalize
@[noinline] def giveBack (n : Nat) (f : Expr → Option Expr → GoalM Unit) (g : Expr → Option Expr → GoalM Unit) : Expr → Option Expr → GoalM Unit := if n = 0 then f else g
def withOne (r : IO.Ref Nat) (e : Expr) (p : Option Expr) : GoalM Unit := do r.modify (· + 1); Order.internalize e p

#eval show MetaM Unit from do
  each "as it is"
  let setAC (f : Expr → Option Expr → GoalM Unit) : IO Unit := withImporting do
    AC.acExt.setMethods (internalize := f) (newEq := AC.processNewEq) (newDiseq := AC.processNewDiseq) (action := Action.ac) (check := AC.check') (checkInv := AC.checkInvariants)
  setAC AC.internalize; each "its own again"
  setAC (fun e p => AC.internalize e p); each "its own by a lambda"
  setAC acAgain; each "its own by a definition"
  setAC (giveBack 0 AC.internalize Order.internalize); each "its own out of a function"
  setAC (giveBack 1 AC.internalize Order.internalize); each "another's out of a function"
  let fs : Array (Expr → Option Expr → GoalM Unit) := #[Order.internalize, Arith.Cutsat.internalize, AC.internalize, Homo.internalize, Arith.Linear.internalize, Arith.CommRing.internalize]
  for i in [0:6] do
    setAC fs[i]!; each s!"number {i} of its own in AC's place"
  let r ← IO.mkRef 0
  setAC (withOne r); each "with an argument given"; IO.println s!"{← r.get} terms"
  let n ← IO.mkRef 0
  setAC (fun e p => do n.modify (· + 1); if (← n.get) % 7 == 3 then throwError "enough at {e}"; AC.internalize e p); each "one that throws now and then"; IO.println s!"{← n.get} terms"
  setAC AC.internalize
  let ext ← withImporting do registerSolverExtension (σ := Array Expr) (return #[])
  let seen ← IO.mkRef 0
  withImporting do ext.setMethods (internalize := fun e p => do
    ext.modifyState fun s => s.push e
    let s ← ext.getState
    let goal ← get
    seen.modify (· + s.size + goal.exprs.size)
    if s.size % 3 == 0 then Order.internalize e p
    if s.size % 4 == 0 then modify fun g => { g with exprs := g.exprs.push g.exprs[0]! |>.pop, appMap := g.appMap })
  each "one that reads and writes the goal"; IO.println s!"{← seen.get} seen"
