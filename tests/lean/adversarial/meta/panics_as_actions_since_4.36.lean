-- min-lean: 4.36.0 (the solvers' states and the folders have another form before)
module
public meta import Lean
import all Lean.Compiler.LCNF.Simp.ConstantFold
import all Lean.Meta.Sym.Pattern
import all Lean.Meta.Tactic.Grind.Arith.CommRing.Inv
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Search
import all Lean.Meta.Tactic.Grind.Core
import all Lean.Meta.Tactic.Grind.Types
/-!
spec 002 FR36: what panics_as_actions.lean and panics_as_actions_of_grind.lean ask, of functions that are otherwise before v4.36.0.
-/
open Lean Meta
meta section
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def nat (n : Nat) : Expr := mkRawNatLit n

section
open Grind
/-- `x` in `grind`'s monad, at a goal `True` -/
def atGoal {α : Type} (show' : α → MetaM String) (x : GoalM α) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  let r ← GrindM.runAtGoal g.mvarId! (← mkDefaultParams {}) fun goal => return (← x.run goal).1
  show' r
def unit (_ : Unit) : MetaM String := return "goes on"
/-- an expression that `grind` hasn't met -/
def ex (n : Nat) : Expr := mkConst (.num `e n)

/-! A ring's state that `grind` never makes -/
open Arith.CommRing Lean.Grind.CommRing in
run_meta do
  let one (what : String) (s : CommRingState → CommRingState) : MetaM Unit :=
    withOptions (·.setBool `grind.debug true) <| say s!"ring, {what}" <| atGoal unit do Arith.CommRing.modify' fun st => { st with rings := #[s default] }; Arith.CommRing.checkInvariants
  for x in [0, 1] do one s!"varMap {x}" fun s => { s with vars := #[ex 0].toPArray', varMap := s.varMap.insert { expr := ex 1 } x }
  one "no varMap" fun s => { s with vars := #[ex 0].toPArray' }
  let x (n : Nat) (k : Nat := 1) : Mon := .mult { x := n, k } .unit
  for (what, p) in [("3", Poly.num 3), ("x0", .add 1 (x 0) (.num 0)), ("0*x0", .add 0 (x 0) (.num 0)), ("x0 + x1", .add 1 (x 0) (.add 1 (x 1) (.num 0))), ("x1 + x0", .add 1 (x 1) (.add 1 (x 0) (.num 0))), ("a unit", .add 2 .unit (.num 0))] do
    let c : EqCnstr := { p, h := default, id := 0, sugar := 0 }
    one s!"{what} in the basis" fun s => { s with basis := [c] }
    one s!"{what} in the queue" fun s => { s with queue := s.queue.insert c }

/-! `cutsat`'s proof of a conflict whose equation says that a variable is `a / b` or `a % b`, and its search with a constraint out of order -/
axiom xInt : Int
axiom yInt : Int
open Arith.Cutsat Int.Internal.Linear in
run_meta do
  let x := mkConst ``xInt
  let y := mkConst ``yInt
  let div := mkApp6 (mkConst ``HDiv.hDiv [0, 0, 0]) Int.mkType Int.mkType Int.mkType (mkApp2 (mkConst ``instHDiv [0]) Int.mkType (mkConst ``Int.instDiv)) x y
  let mod := mkApp6 (mkConst ``HMod.hMod [0, 0, 0]) Int.mkType Int.mkType Int.mkType (mkApp2 (mkConst ``instHMod [0]) Int.mkType (mkConst ``Int.instMod)) x y
  let nl := toExpr (17 : Int)
  let c (k : Int) (v : Nat) : EqCnstr := { p := .add 1 v (.num (-k)), h := .defn x (.num 0) }
  for (what, h) in [("div", fun y? => EqCnstrProof.div 3 y? (c 3 1)), ("mod", fun y? => .mod 3 y? (c 3 1))] do for y? in [none, some 0] do
    say s!"conflict by {what} {y?}" <| atGoal (fun (r, closed) => return s!"{r} {closed}") do
      Arith.Cutsat.modify' fun s => { s with vars := #[x, y, div, mod, nl].toPArray', varMap := [x, y, div, mod, nl].zipIdx.foldl (fun m (e, i) => m.insert { expr := e } i) s.varMap, conflict? := some (.eq { p := .add 1 (if what == "div" then 2 else 3) (.num (-1)), h := h y? }) }
      let r ← Arith.Cutsat.check
      return (r, ← isInconsistent)
end

open Sym
def sym {α : Type} (x : SymM α) (s : α → String) : MetaM String := return s (← SymM.run x)

/-! `Sym`'s patterns, one that is a `let` -/
run_meta do
  let aLet := Expr.letE `x (mkConst ``Nat) (nat 0) (.bvar 0) false
  let pat (p : Expr) : Pattern := { levelParams := [], varTypes := #[mkConst ``Nat], varInfos? := none, pattern := p, fnInfos := {}, checkTypeMask? := none }
  for (s, p) in [("a let", aLet), ("a number", nat 3), ("a variable", .bvar 0), ("succ of a let", mkApp (mkConst ``Nat.succ) aLet)] do
    for (t, e) in [("a let", aLet), ("a number", nat 3), ("a constant", mkConst ``Nat.zero), ("succ 3", mkApp (mkConst ``Nat.succ) (nat 3))] do
      say s!"match? {s} {t}" (sym (do (pat p).match? (← shareCommon e)) (s!"{·.map (·.args)}"))
      say s!"unify? {s} {t}" (sym (do (pat p).unify? (← shareCommon e)) (s!"{·.map (·.args)}"))
      say s!"isDefEqMain {s} {t}" (sym (isDefEqMainImpl p e {}) (s!"{·}"))
  -- a metavariable's context that has declarations but no last one
  let hole : LocalContext := { (← getLCtx) with decls := (PersistentArray.empty.push none).push none }
  for (s, lctx) in [("no declaration", ({} : LocalContext)), ("holes", hole)] do
    let g ← mkFreshExprMVarAt lctx #[] (mkConst ``True)
    say s!"getMaxFVar? {s}" (sym (getMaxFVar? g) (s!"{·.isSome}"))

/-! Constant folding with two zeros that aren't the same number -/
open Compiler.LCNF Compiler.LCNF.Simp.ConstantFold in
run_meta do
  -- `x` is 5, `y` anything
  let args : Array (Arg .pure) := #[.fvar ⟨`x⟩, .fvar ⟨`y⟩]
  let run (f : Folder) (args : Array (Arg .pure)) : MetaM String := do
    let r : Option (LetValue .pure) ← CompilerM.run do
      modifyLCtx (·.addLetDecl (pu := .pure) { fvarId := ⟨`x⟩, binderName := `x, type := mkConst ``USize, value := .lit (.usize 5) })
      (f args).run' #[]
    return match r with | none => "none" | some (.lit (.usize v)) => s!"{v}" | _ => "another"
  for (a, b) in [((0 : UInt64), (0 : UInt32)), (18446744073709551615, 55296), (4294967296, 0)] do
    say s!"sameArgUSize {a} {b}" (run (Folder.sameArgUSize a b) #[args[0]!, args[0]!])
    say s!"sameArgUSize {a} {b}, two" (run (Folder.sameArgUSize a b) args)
    for five in [5, 6] do
      say s!"leftAnnihilatorUSize {five} {a} {b}" (run (Folder.leftAnnihilatorUSize five 5 a b) args)
      say s!"rightAnnihilatorUSize {five} {a} {b}" (run (Folder.rightAnnihilatorUSize five 5 a b) args.reverse)
end
