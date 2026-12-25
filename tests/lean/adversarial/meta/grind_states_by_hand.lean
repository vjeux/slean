-- min-lean: 4.36.0 (`Arith.CommRing.CommRingState` is new there)
module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Linear.Search
import all Lean.Meta.Tactic.Grind.Arith.Linear.Util
import all Lean.Meta.Tactic.Grind.Arith.Linear.StructId
import all Lean.Meta.Tactic.Grind.Arith.Linear.Inv
import all Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq
import all Lean.Meta.Tactic.Grind.Arith.CommRing.Inv
import all Lean.Meta.Tactic.Grind.AC.Inv
import all Lean.Meta.Tactic.Grind.Order.Assert
import all Lean.Meta.Tactic.Grind.Main
import all Lean.Meta.Tactic.Simp.Rewrite
import all Lean.Elab.InfoTree.Main
import all Lean.Meta.Tactic.Grind.AC.Util
import all Lean.Meta.Tactic.Grind.Order.Util
import all Lean.Meta.Tactic.Grind.Order.OrderM
import all Lean.Server.Snapshots
import all Lean.Meta.Tactic.Grind.Order.Internalize
import all Lean.Meta.Tactic.Grind.Cases
import all Lean.Meta.Tactic.Grind.Arith.CommRing.RingId
import all Lean.Meta.Tactic.Grind.Arith.CommRing.Types
import all Lean.IdentifierSuggestion
import all Lean.Meta.Tactic.Grind.Arith.CommRing.RingM
import all Lean.Meta.Tactic.Grind.Arith.CommRing.PP
import all Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM
/-!
spec 002 FR36: `grind_states_by_hand_cutsat.lean` for the states of the rings, the semirings, AC and the order solver, a local context, `simp`'s discharger,
the names of auto-bound variables and the info trees.
-/
open Lean Meta Grind

meta section
def forms {α : Type} (xs : Array α) : List (String × PArray α) :=
  let p := xs.toPArray'
  [("right", p)] ++ [0, 1, 2, 5].map (fun size => (s!"size {size}", { p with size })) ++
  [("all in the root", { root := .node #[.leaf xs], tail := #[], size := xs.size, shift := 5, tailOff := xs.size }), ("all in the root, size 0", { root := .node #[.leaf xs], tail := #[], size := 0, shift := 5, tailOff := 32 }),
   ("all in the root, tailOff 0", { root := .node #[.leaf xs], tail := #[], size := xs.size, shift := 5, tailOff := 0 }), ("a leaf for a root", { root := .leaf xs, tail := #[], size := xs.size, shift := 5, tailOff := xs.size }),
   ("in both", { p with root := .node #[.leaf xs] }), ("nothing", {})]
/-- how an array looks, whole -/
partial def shape {α : Type} (f : α → String) (a : PArray α) : String :=
  let rec node : PersistentArrayNode α → String | .node cs => s!"<{(cs.map node).toList}>" | .leaf xs => s!"{(xs.map f).toList}"
  s!"{node a.root} {(a.tail.map f).toList} {a.size} {a.shift} {a.tailOff}"
def atGoal (x : GoalM String) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  try GrindM.runAtGoal g.mvarId! (← mkDefaultParams {}) fun goal => return (← x.run goal).1
  catch e => return s!"error: {← e.toMessageData.toString}"
def say (what : String) (x : MetaM String) : MetaM Unit := do
  IO.println s!"{what}: {← x}"
def int : Expr := mkConst ``Int
def nats (s : Std.TreeSet Nat) : String := s!"{s.toList}"

def tried (x : GoalM Unit) : GoalM String := do try x; return "right" catch _ => return "wrong"

run_meta do
  let vars ← #[`a, `b, `c, `d].mapM fun n => mkFreshExprMVar int (userName := n)
  let varMap := vars.zipIdx.foldl (fun m (e, i) => m.insert ⟨e⟩ i) ({} : PHashMap ExprPtr Nat)
  let ac : AC.Struct := { id := 0, type := int, u := 1, op := mkConst ``Int.add, neutral? := none, assocInst := mkConst ``trivial, idempotentInst? := none, commInst? := none, neutralInst? := none, varMap }
  let runAC (s : AC.Struct) (x : AC.ACM String) := atGoal do AC.modify' fun st => { st with structs := #[s] }; AC.ACM.run 0 x
  for (what, a) in forms vars do
    say s!"ac, {what}" <| runAC { ac with vars := a } do
      let r ← tried (AC.checkVars { opId := 0 }); let e ← mkFreshExprMVar int; let x ← AC.mkVar e; return s!"{r} {x} {(← AC.getStruct).vars.size} {(← AC.getStruct).vars[2]!}"
    say s!"ac, {what}, vars" <| runAC { ac with vars := a } do return s!"{(← AC.getStruct).vars.toList}"
  let order : Order.Struct := { (default : Order.Struct) with nodes := vars.toPArray', nodeMap := varMap }
  let runO (s : Order.Struct) (x : Order.OrderM String) := atGoal do Order.modify' fun st => { st with structs := #[s] }; Order.OrderM.run 0 x
  let w (k : Int) : Order.Weight := { k, strict := false }
  let lists : Array (AssocList Nat Order.Weight) := #[.nil, .cons 1 (w 1) .nil, .cons 2 (w 2) (.cons 3 (w 3) .nil), .nil]
  let ws (l : AssocList Nat Order.Weight) := s!"{l.toList.map fun (a, b) => (a, b.k)}"
  for (what, a) in forms lists do
    say s!"order, {what}, setDist" <| runO { order with sources := a, targets := a } do
      Order.setDist 1 3 (w 7); Order.setDist 4 40 (w 8); return s!"{shape ws (← Order.getStruct).sources} {shape ws (← Order.getStruct).targets}"
    say s!"order, {what}, getDist?" <| runO { order with sources := a, targets := a } do return s!"{(← Order.getDist? 2 3).map (·.k)} {(← Order.getDist? 1 1).map (·.k)}"
  let proofs : Array (AssocList Nat Order.ProofInfo) := #[.nil, .cons 1 ⟨0, w 1, vars[0]!⟩ .nil, .nil, .nil]
  for (what, a) in forms proofs do
    say s!"order, {what}, setProof" <| runO { order with proofs := a } do Order.setProof 1 3 ⟨2, w 3, vars[1]!⟩; Order.setProof 40 3 ⟨2, w 3, vars[1]!⟩; return s!"{shape (fun l => s!"{l.toList.map (·.1)}") (← Order.getStruct).proofs}"
  for (what, a) in forms vars do
    say s!"order, {what}, nodes" <| runO { order with nodes := a } do let e ← mkFreshExprMVar int; let n ← Order.mkNode e; return s!"{n} {(← Order.getStruct).nodes.size}"
  -- the commutative rings
  let ringState : Arith.CommRing.CommRingState := { vars := vars.toPArray', varMap }
  for (what, a) in forms vars do
    say s!"ring, {what}" <| atGoal do
      let some id ← Arith.CommRing.getCommRingId? int | return "no ring"
      Arith.CommRing.RingM.run id do
        Arith.CommRing.modifyCommRingState fun _ => { ringState with vars := a }
        let r ← tried (Arith.CommRing.checkVars { ringId := id })
        let v ← [0, 3, 4, 40].mapM fun x => do return (← Arith.CommRing.getRingState).vars[x]!
        return s!"{r} {v}"

/-- the locals of a goal, in each of the forms -/
def goals : MetaM (List (String × MVarId × LocalContext)) :=
  withLocalDeclD `p (mkSort 0) fun p => withLocalDeclD `q (mkSort 0) fun q => withLocalDeclD `h p fun _ => withLocalDeclD `h' (mkForall `x .default p q) fun _ => do
    let lctx ← getLCtx
    (forms lctx.decls.toArray).mapM fun (what, decls) => do
      let lctx := { lctx with decls }
      let g ← withLCtx lctx (← getLocalInstances) <| mkFreshExprSyntheticOpaqueMVar q
      return (what, g.mvarId!, lctx)
run_meta do
  for (what, g, lctx) in ← goals do
    say s!"goal, {what}, grind" do
      let params ← mkDefaultParams { clean := false, revert := false }
      try GrindM.runAtGoal g params fun goal => return s!"next {goal.nextDeclIdx}, {goal.inconsistent}, {goal.exprs.toList.length}" catch e => return s!"error: {(← e.toMessageData.toString).take 300}"
    say s!"goal, {what}, processHypotheses" do
      let params ← mkDefaultParams { clean := false, revert := false }
      try
        GrindM.run (params := params) do
          let goal ← mkGoalCore g
          let mut r := #[]
          for next in [0, 1, 2, 3, 4, 9] do
            let goal' ← processHypotheses { goal with nextDeclIdx := next }; r := r.push (goal'.nextDeclIdx, goal'.exprs.toList.length)
          let goal' ← processHypotheses goal (num? := some 2); return s!"{r} {goal'.nextDeclIdx} {goal'.exprs.toList.length}"
      catch e => return s!"error: {(← e.toMessageData.toString).take 300}"
    say s!"goal, {what}, simp's discharger" <| g.withContext do
      let ctx ← Simp.mkContext {}
      let mut r := #[]
      for type in ← lctx.decls.toList.filterMapM fun d? => d?.mapM fun d => pure d.type do
        let (p, _) ← Simp.SimpM.run ctx (k := Simp.dischargeUsingAssumption? type); r := r.push (toString p)
      return s!"{r}"
    say s!"goal, {what}, simple variables" <| g.withContext do return s!"{← (lctx.foldl (fun a d => a.push d.toExpr) #[]).mapM fun e => Grind.isSimpleFVar e}"

open Elab in
run_meta do
  for (what, g, lctx) in ← goals do
    let exps := lctx.foldl (fun a d => a.push d.toExpr) #[]
    say s!"auto-bound, {what}" <| g.withContext do
      let mut r := #[]
      for (what', bound) in forms exps do
        let x := exps[0]!
        let m ← Term.TermElabM.run' <| withReader (fun c => { c with autoBoundImplicitContext := some { autoImplicitEnabled := true, boundVariables := bound } }) (Term.hintAutoImplicitFailure x); r := r.push (what', decide ((← m.toString).length > 9))
      return s!"{r}"
  let trees := #[1, 2, 3].map fun n => InfoTree.hole ⟨.num `m n⟩
  let name : InfoTree → String | .hole m => toString m.name | _ => "tree"
  for (what, a) in forms trees do
    say s!"trees, {what}, withInfoHole" do
      let saved ← getResetInfoTrees
      withInfoHole ⟨`m⟩ (modifyInfoState fun s => { s with trees := a })
      let s ← getInfoState; modifyInfoState fun s => { s with trees := saved, assignment := {} }
      return s!"{(s.assignment.find? ⟨`m⟩).map name}"
    say s!"trees, {what}, infoTree" do return name ((Server.Snapshots.Snapshot.mk .missing {} { (Command.mkState (← getEnv)) with infoState := { enabled := true, trees := a } }).infoTree)
end
