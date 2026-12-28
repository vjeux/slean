module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq
import all Lean.Meta.Tactic.Grind.Internalize
import all Lean.Meta.Tactic.Grind.Propagate
import all Lean.Elab.Tactic.Grind.ShowState
import all Lean.Elab.Tactic.Grind.Trace
import all Lean.Elab.Tactic.Grind.Have
import all Lean.Elab.Tactic.Grind.BuiltinTactic
import all Lean.Elab.Tactic.Grind.Param
import all Lean.Elab.PreDefinition.Structural.FindRecArg
import all Lean.Meta.Tactic.Grind.Arith.CommRing.SafePoly
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
import all Lean.Meta.Tactic.Grind.Arith.Linear.Model
import all Lean.Meta.Tactic.Grind.MBTC
import all Lean.Meta.Tactic.Grind.PP
import all Lean.Meta.Tactic.Grind.Inv
/-!
spec 002 FR36: `grind`'s functions ask for a structure, a ring, a node or a type where Lean asks for it, also where the answer doesn't matter: in a `do`
block Lean runs an action inside of a condition before the condition. And a syntax that isn't what a tactic's pattern says is refused before anything else.
-/
open Lean Meta Grind

meta section

/-- `x` in `grind`'s monad, at a goal `True` -/
def atGoal {α : Type} (show' : α → MetaM String) (x : GoalM α) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  try
    let r ← GrindM.runAtGoal g.mvarId! (← mkDefaultParams {}) fun goal => return (← x.run goal).1
    show' r
  catch e => return s!"error: {← e.toMessageData.toString}"
def say (what : String) (x : MetaM String) : MetaM Unit := do IO.println s!"{what}: {← x}"
def nothing : Unit → MetaM String := fun _ => return "()"
def int : Expr := mkConst ``Int

-- a structure that isn't there, and a polynomial that has nothing to ask it for
open Arith.Linear in
run_meta do
  for p in [Linarith.Poly.nil, .add 2 0 .nil] do
    say "linear findVarToSubst" (atGoal (fun s => return s!"{s.isSome}") (LinearM.run 7 (Linarith.Poly.findVarToSubst p)))
    say "linear substVar" (atGoal (fun s => return s!"{s.isSome}") (LinearM.run 7 (Linarith.Poly.substVar p)))
    say "linear assert" (atGoal nothing (LinearM.run 7 (EqCnstr.assert { p, h := .core int int .zero .zero })))
-- a ring that isn't there
open Arith.CommRing in
run_meta do
  for p in [Lean.Grind.CommRing.Poly.num 3, .add 2 (.mult ⟨0, 1⟩ .unit) (.num 1)] do
    for q in [Lean.Grind.CommRing.Poly.num 3, .add 2 (.mult ⟨0, 1⟩ .unit) (.num 1)] do
      say "ring simpM?" (atGoal (fun s => return s!"{s.isSome}") (RingM.run 7 (Lean.Grind.CommRing.Poly.simpM? p q)))
      say "ring spolM" (atGoal (fun s => return s!"{s.k₁}") (RingM.run 7 (Lean.Grind.CommRing.Poly.spolM p q)))
-- the type of a term that has none
run_meta do
  let bad := mkConst `nowhere
  for e in [Expr.forallE `x bad (mkConst ``True) .default, .forallE `x (.forallE `y bad (.bvar 0) .default) (mkConst ``True) .default, .forallE `x (mkConst ``True) (mkConst ``True) .default] do
    say s!"checkAndAddSplitCandidate {e}" (atGoal nothing (checkAndAddSplitCandidate e))
-- a goal whose list of terms has one that isn't internalized, and one twice: what goes through the list meets both
def withTerms (es : List Expr) (x : GoalM α) : GoalM α := do
  modify fun s => { s with exprs := es.foldl (·.push ·) s.exprs }
  x
run_meta do
  let a ← mkFreshExprMVar int (userName := `a)
  let three := toExpr (3 : Int)
  for (what, es) in [("none", []), ("a term without a node", [a]), ("two of them", [three, a])] do
    let say (s : String) (x : MetaM String) := say s!"{what}, {s}" x
    say "Goal.ppState" (atGoal (·.toString) (withTerms es do (← get).ppState))
    say "Goal.getEqcs" (atGoal (fun l => return s!"{l}") (withTerms es do return (← get).getEqcs (sort := true)))
    say "cutsat mkModel" (atGoal (fun m => return s!"{m.map (·.1)}") (withTerms es do Arith.Cutsat.mkModel (← get)))
    say "finalizeModel" (atGoal (fun m => return s!"{m.map (·.1)}") (withTerms es do Arith.finalizeModel (← get) (fun _ => return false) {}))
    say "forEachENode" (atGoal nothing (withTerms es (forEachENode fun _ => return ())))
    say "checkInvariants" (atGoal nothing (withTerms es (withOptions (grind.debug.set · true) (checkInvariants))))
    say "mbtc" (atGoal (fun b => return s!"{b}") (withTerms es (mbtc { hasTheoryVar := fun _ => return false, isInterpreted := fun _ => return false, eqAssignment := fun _ _ => return false })))
-- a term that has a node, and is in the list a second time
run_meta do
  let plus ← mkAppM ``HAdd.hAdd #[toExpr (3 : Int), toExpr (4 : Int)]
  let twice (x : Expr → GoalM String) : MetaM String := atGoal pure do
    let e ← Sym.shareCommon plus
    internalize e 0
    let l := (← get).exprs.toList
    withTerms (l.drop 6) (x e)
  say "twice, Goal.getEqcs" (twice fun _ => return s!"{(← get).getEqcs (sort := true)}")
  say "twice, finalizeModel" (twice fun _ => return s!"{(← Arith.finalizeModel (← get) (fun _ => return true) {}).map (·.1)}")
  say "twice, Goal.ppState" (twice fun _ => do return s!"{((← (← (← get).ppState).toString).splitOn "\n").length} lines")
  say "twice, checkInvariants" (twice fun _ => do withOptions (grind.debug.set · true) (checkInvariants (expensive := true)); return "()")

-- an array whose `size` says less than it holds
open Elab.Tactic.Grind in
run_meta do
  let thm (n : Name) : EMatchTheorem := { levelParams := #[], proof := mkConst n, numParams := 0, patterns := [], cnstrs := [], symbols := [], origin := .stx n .missing, kind := .default false, minIndexable := false }
  let thms : PArray EMatchTheorem := #[thm `a, thm `b, thm `c].toPArray'
  for size in [0, 1, 3, 7] do
    say s!"filterThms {size}" (atGoal (fun s => return s) do
      let r ← filterThms { thms with size }
      return s!"{r.size} {r.toList.map (·.origin.key)}")

-- the tactics' syntax, whole and with each part another one: what doesn't match is refused before the goals are asked for
open Elab Tactic Elab.Tactic.Grind in
def tactic (t : GrindTactic) (stx : Syntax) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  let x : TacticM Unit := do discard <| GrindTacticM.runAtGoal g.mvarId! (← mkDefaultParams {}) do setGoals []; t stx
  try
    discard <| (Tactic.run g.mvarId! x).run'
    return "done"
  catch
    | .internal id _ => return s!"internal exception {← id.getName}"
    | e => return s!"error: {← e.toMessageData.toString}"
open Elab Tactic Elab.Tactic.Grind in
run_meta do
  let node (k : Name) (args : Array Syntax) := Syntax.node .none (`Lean.Parser.Tactic.Grind ++ k) args
  let atom (s : String) := Syntax.atom .none s
  let null (args : Array Syntax) := mkNullNode args
  let ident := mkIdent `x
  let filter := node `grind_filter_ #[ident]
  let filters := [("no filter", node `grindFilter #[null #[]]), ("a filter", node `grindFilter #[null #[filter]]), ("two filters", node `grindFilter #[null #[filter, filter]]),
    ("another node", node `other #[null #[]]), ("not in a node", null #[]), ("missing", .missing), ("a filter that is missing", node `grindFilter #[.missing])]
  for (name, t) in [(`showAsserted, evalShowAsserted), (`showTrue, evalShowTrue), (`showFalse, evalShowFalse), (`showEqcs, evalShowEqcs), (`showState, evalShowState), (`showCases, evalShowCases),
      (`casesTrace, evalCasesTrace)] do
    for (what, f) in filters do
      say s!"{name}, {what}" (tactic t (node name #[atom "show", f]))
    say s!"{name}, another tactic" (tactic t (node `other #[atom "show", node `grindFilter #[null #[]]]))
    say s!"{name}, missing" (tactic t .missing)
  for (what, seq) in [("a sequence", node `grindSeq #[node `grindSeq1Indented #[null #[]]]), ("another node", node `other #[]), ("missing", .missing)] do
    say s!"showTerm, {what}" (tactic evalShowTerm (node `showTerm #[atom "show_term", seq]))
  say "showTerm, another tactic" (tactic evalShowTerm (node `other #[atom "show_term", node `grindSeq #[]]))
  let only := null #[atom "only"]
  let params := null #[atom "[", null #[], atom "]"]
  for (name, t) in [(`finish, evalFinish), (`finishTrace, evalFinishTrace)] do
    for (what, parts) in [("nothing", #[null #[], null #[], null #[]]), ("only and no parameter", #[null #[], only, params]), ("only twice", #[null #[], null #[atom "only", atom "only"], null #[]]),
        ("parameters without a bracket", #[null #[], only, null #[atom "[", null #[]]]), ("no list", #[null #[], only, atom "["]), ("two parts missing", #[null #[]])] do
      say s!"{name}, {what}" (tactic t (node name (#[atom "finish"] ++ parts)))
    say s!"{name}, another tactic" (tactic t (node `other #[atom "finish", null #[], null #[], null #[]]))
  for (what, x) in [("a name", null #[ident]), ("no name", null #[]), ("a string for a name", null #[Syntax.mkStrLit "x"]), ("two names", null #[ident, ident]), ("missing", .missing)] do
    say s!"haveSilent, {what}" (tactic evalHaveSilent (node `haveSilent #[atom "have", x, atom ":", mkIdent `True]))
  say "haveSilent, another tactic" (tactic evalHaveSilent (node `other #[atom "have", null #[], atom ":", mkIdent `True]))

-- the other places where a condition's action comes first
open Elab.Structural in
run_meta do
  let n := toExpr 3
  for ys in [#[n], #[mkConst ``Nat]] do
    say "hasBadIndexDep?" do try return s!"{(← hasBadIndexDep? ys ys).isSome}" catch e => e.toMessageData.toString
run_meta do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  for synthAssigned in [true, false] do
    say s!"synthAppInstances {synthAssigned}" do
      try synthAppInstances `apply m.mvarId! #[mkConst ``Nat.zero] #[.instImplicit] synthAssigned true; return "()" catch e => e.toMessageData.toString
end
