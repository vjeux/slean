import Lean
/-!
spec 002 FR36: `grind`'s modules read their arrays with `xs[i]!`. Where the variable isn't there, the action reports the panic and goes on with the
type's default, and so do their ports: each reader of the linear, order, AC and cutsat modules, with an empty structure.
-/
open Lean Meta Grind

/-- `x` in `grind`'s monad, at a goal `True` -/
def atGoal {α : Type} (show' : α → MetaM String) (x : GoalM α) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  try
    let r ← GrindM.runAtGoal g.mvarId! (← mkDefaultParams {}) fun goal => return (← x.run goal).1
    show' r
  catch e => return s!"error: {← e.toMessageData.toString}"
def expr (e : Expr) : MetaM String := return s!"{e}"
def say (what : String) (x : MetaM String) : MetaM Unit := do IO.println s!"{what}: {← x}"
/-- a structure that has nothing in it -/
def linear {α : Type} (x : Arith.Linear.LinearM α) : GoalM α := do
  Arith.Linear.modify' fun s => { s with structs := #[default] }
  Arith.Linear.LinearM.run 0 x
def order {α : Type} (x : Order.OrderM α) : GoalM α := do
  Order.modify' fun s => { s with structs := #[default] }
  Order.OrderM.run 0 x
def ac {α : Type} (x : AC.ACM α) : GoalM α := do
  AC.modify' fun s => { s with structs := #[default] }
  AC.ACM.run 0 x

open Arith.Linear in
run_meta do
  for x in [0, 3, 2^64] do
    say "linear getVar" (atGoal expr (linear (getVar x)))
    say "linear eliminated" (atGoal (fun b => return s!"{b}") (linear (eliminated x)))
    say "linear getOccursOf" (atGoal (fun s => return s!"{s.toList}") (linear (getOccursOf x)))
    say "linear findVarToSubst" (atGoal (fun s => return s!"{s.map fun (k, x, _) => (k, x)}") (linear (Linarith.Poly.findVarToSubst (.add 2 x .nil))))
    say "linear denoteExpr" (atGoal expr (linear (Linarith.Poly.denoteExpr (.add 2 x (.add 1 x .nil)))))
    say "linear eval?" (atGoal (fun s => return s!"{s.map fun r => (r.num, r.den)}") (linear (Linarith.Poly.eval? (.add 2 x .nil))))
open Order in
run_meta do
  for x in [0, 3, 2^64] do
    say "order getExpr" (atGoal expr (order (getExpr x)))
    say "order getDist?" (atGoal (fun s => return s!"{s.map (·.k)}") (order (getDist? x 1)))
    say "order getProof?" (atGoal (fun s => return s!"{s.map (·.w)}") (order (getProof? x 1)))
open AC in
run_meta do
  for x in [0, 3, 2^64] do
    say "ac denoteExpr" (atGoal expr (ac (Lean.Grind.AC.Seq.denoteExpr (M := ACM) (.cons x (.var x)))))
    say "ac denoteExpr" (atGoal expr (ac (Lean.Grind.AC.Expr.denoteExpr (M := ACM) (.op (.var x) (.var 1)))))
open Arith.Cutsat in
run_meta do
  for x in [0, 3, 2^64] do
    say "cutsat getVar" (atGoal expr (Arith.Cutsat.getVar x))
    say "cutsat eliminated" (atGoal (fun b => return s!"{b}") (Arith.Cutsat.eliminated x))
    say "cutsat getOccursOf" (atGoal (fun s => return s!"{s.toList}") (Arith.Cutsat.getOccursOf x))
    say "cutsat pp" (atGoal (·.toString) (Int.Internal.Linear.Poly.pp (.add 2 x (.num 1))))
    say "cutsat denoteExpr'" (atGoal expr (Int.Internal.Linear.Poly.denoteExpr' (.add 2 x (.num 1))))
    say "cutsat eval?" (atGoal (fun s => return s!"{s.map fun r => (r.num, r.den)}") (Int.Internal.Linear.Poly.eval? (.add 2 x (.num 1))))
    say "cutsat isInt" (atGoal (fun b => return s!"{b}") (Arith.Cutsat.isIntTerm (.fvar ⟨.num `x x⟩)))
