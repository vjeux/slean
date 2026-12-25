module
public meta import Lean
import all Lean.Meta.Basic
import all Lean.Meta.Tactic.Grind.AC.Eq
import all Lean.Meta.Tactic.Grind.AC.Inv
import all Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr
import all Lean.Meta.Tactic.Grind.Arith.CommRing.Inv
import all Lean.Meta.Tactic.Grind.Arith.Linear.Search
import all Lean.Meta.Tactic.Grind.EMatch
import all Lean.Meta.Tactic.Grind.Main
import all Lean.Meta.Tactic.Grind.PP
import all Lean.Meta.Tactic.Simp.Diagnostics
import all Lean.Elab.Tactic.Grind.ShowState
/-!
spec 002 FR36: a `PersistentArray` is a structure without proofs, so its `size` can say something else than it holds. What goes through one with `for`,
`toArray` or `foldl` meets its elements, all of them; `isEmpty` goes by `size`. Each function of `Meta`, `simp` and `grind` that goes through such an
array of its state, with one whose `size` is right, too small or too large.
-/
open Lean Meta Grind

meta section

def sizes : List (String × Nat) := [("right", 3), ("none", 0), ("two", 2), ("nine", 9)]
/-- three elements, and a size -/
def three {α : Type} (a b c : α) (size : Nat) : PArray α := { #[a, b, c].toPArray' with size }
/-- `x` in `grind`'s monad, at a goal `True` -/
def atGoal {α : Type} (show' : α → MetaM String) (x : GoalM α) (config : Grind.Config := {}) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  try
    let r ← GrindM.runAtGoal g.mvarId! (← mkDefaultParams config) fun goal => return (← x.run goal).1
    show' r
  catch e => return s!"error: {← e.toMessageData.toString}"
def say (what : String) (x : MetaM String) : MetaM Unit := do IO.println s!"{what}: {← x}"
def nat (n : Nat) : Expr := toExpr n
def decl (n : Name) : Expr := mkConst n

run_meta do
  for (what, size) in sizes do
    -- the level equations that wait
    say s!"{what}, processPostponed" do
      let us ← [(), (), ()].mapM fun _ => mkFreshLevelMVar
      let e (u : Level) (n : Nat) : PostponedEntry := { ref := .missing, lhs := u, rhs := .ofNat n, ctx? := none }
      let ps := match us with | [u, v, w] => three (e u 1) (e v 2) (e w 3) size | _ => {}
      modify fun s => { s with postponed := ps }
      let r ← processPostponedStep false
      return s!"{r} {← us.mapM fun u => do return toString (← instantiateLevelMVars u)}"
    -- `simp`'s theorems with bad keys
    say s!"{what}, theorems with bad keys" do
      let thm (n : Name) : SimpTheorem := { keys := #[], proof := mkConst n, origin := .decl n, rfl := false }
      let s ← Simp.mkTheoremsWithBadKeySummary (three (thm ``Nat.add_comm) (thm ``Nat.mul_comm) (thm ``Nat.zero_add) size)
      return s!"{s.data.size} {← s.data.toList.mapM (·.toString)}"

def matches' (n : Nat) (o : Option Nat) : Nat := match n, o with | 0, none => 1 | 0, some x => x | n+1, _ => n
#guard_msgs (drop info) in
run_meta discard <| Match.getEquationsFor ``matches'.match_1
-- a goal's facts and theorems, as they're printed; the theorems of a round of E-matching; those from `match`; what a call gives besides
def theorem' (n : Name) (numParams : Nat := 0) : EMatchTheorem :=
  { levelParams := #[], proof := mkConst n, numParams, patterns := [mkApp (mkConst `p) (mkBVar 0)], symbols := [], origin := .decl n, kind := .default false, minIndexable := false }
run_meta do
  for (what, size) in sizes do
    say s!"{what}, goalDiagToMessageData" <| atGoal (·.toString) do
      modify fun s => { s with facts := three (decl ``True) (decl ``False) (decl ``Nat) size, ematch.thms := three (theorem' `a) (theorem' `b) (theorem' `c) size,
                               ematch.newThms := three (theorem' `d) (theorem' `e) (theorem' `f) size }
      goalDiagToMessageData (← get) {} #[]
    say s!"{what}, ematchCore" <| atGoal pure do
      modify fun s => { s with ematch.newThms := three (theorem' ``Nat.add_comm 2) (theorem' ``trivial) (theorem' ``Nat.mul_comm 2) size }
      discard <| ematchCore #[]
      let s := (← get).ematch
      return s!"{s.thms.size} {s.thms.toList.map (·.origin.key)} {s.newThms.size}"
    say s!"{what}, getActiveMatchEqTheorems" <| atGoal pure do
      modify fun s => { s with ematch.thms := three (theorem' ``matches'.match_1.eq_1) (theorem' ``Nat.add_comm) (theorem' ``matches'.match_1.eq_2) size }
      return s!"{(← (← get).getActiveMatchEqTheorems).toList.map (·.origin.key)}"
    say s!"{what}, assertExtra" <| atGoal pure do
      let params ← mkDefaultParams {}
      assertExtra { params with extraFacts := three (decl ``trivial) (decl ``Nat.zero_le) (decl ``Nat.le_refl) size, extra := three (theorem' `a) (theorem' `b) (theorem' `c) size }
      let s ← get
      return s!"{s.newRawFacts.toArray.size} {(s.ematch.thms.toList ++ s.ematch.newThms.toList).map (·.origin.key)}"
    say s!"{what}, mkGlobalDiag" do
      let split (n : Nat) : SplitDiagInfo := { lctx := {}, c := toExpr n, gen := 0, numCases := n, splitSource := .input }
      return s!"{← (← mkGlobalDiag {} {} (three (split 2) (split 1) (split 5) size) {}).mapM (·.toString)}"

/-- the private declaration `n` of the module `m`; two modules have one of the name `checkDiseqs` -/
elab "private% " m:ident n:ident : term => return mkConst (mkPrivateNameCore m.getId n.getId)

/-- what `x` traces under `cls` -/
def traces (cls : Name) (x : GoalM Unit) : GoalM String := do
  let old ← getTraces
  setTraceState {}
  withOptions (·.set cls true) x
  let new ← getTraces
  modifyTraces fun _ => old
  return toString (← new.toList.mapM fun t => t.msg.toString)

-- the ring's disequalities, variables and terms
open Arith.CommRing in
run_meta do
  let int := mkConst ``Int
  let a ← mkFreshExprMVar int (userName := `a)
  let b ← mkFreshExprMVar int (userName := `b)
  let c ← mkFreshExprMVar int (userName := `c)
  let poly (x : Nat) : Lean.Grind.CommRing.Poly := .add 1 (.mult ⟨x, 1⟩ .unit) (.num 0)
  let diseq (p : Lean.Grind.CommRing.Poly) : DiseqCnstr := { lhs := nat 1, rhs := nat 2, rlhs := .num 1, rrhs := .num 0, d := .input p, ofSemiring? := none }
  let atRing (x : RingM String) := atGoal pure do
    let some ringId ← getCommRingId? int | return "no ring"
    RingM.run ringId x
  for (what, size) in sizes do
    say s!"{what}, ring: checkDiseqs of the solver" <| atRing do
      modifyCommRingState fun s => { s with diseqs := three (diseq (poly 0)) (diseq (poly 1)) (diseq (poly 2)) size }
      (private% Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr Lean.Meta.Grind.Arith.CommRing.checkDiseqs : RingM Unit)
      return s!"{(← getCommRingState).diseqs.toList.length}"
    say s!"{what}, ring: checkDiseqs of the invariants" <| atRing do
      modifyCommRingState fun s => { s with diseqs := three (diseq (poly 0)) (diseq (poly 1)) (diseq (.num 1)) size }
      (private% Lean.Meta.Tactic.Grind.Arith.CommRing.Inv Lean.Meta.Grind.Arith.CommRing.checkDiseqs : RingM Unit)
      return "()"
    say s!"{what}, ring: propagateEqs" <| atRing do
      let denote (s : PHashMap ExprPtr RingExpr) (x : Expr) (n : Int) := s.insert { expr := x } (.num n)
      modifyCommRingState fun s => { s with denoteEntries := three (nat 1, .num 1) (nat 2, .num 2) (nat 3, .num 3) size, vars := three a b c size,
                                            denote := denote (denote (denote s.denote a 5) b 6) c 7 }
      let r ← getRingId
      traces `trace.grind.debug.ring.impEq (discard <| RingM.run r propagateEqs)

-- an operation's disequalities, variables and terms
open Arith AC in
run_meta do
  let int := mkConst ``Int
  let a ← mkFreshExprMVar int (userName := `a)
  let b ← mkFreshExprMVar int (userName := `b)
  let c ← mkFreshExprMVar int (userName := `c)
  let op := mkConst `op
  let struct : AC.Struct := { id := 0, type := int, u := 1, op, neutral? := none, assocInst := op, idempotentInst? := none, commInst? := none, neutralInst? := none }
  let atOp (s : AC.Struct) (x : ACM String) := atGoal pure do
    AC.modify' fun s' => { s' with structs := #[s] }
    ACM.run 0 x
  let diseq (n : Nat) : AC.DiseqCnstr := { lhs := .var n, rhs := .var 9, h := .core a b (.var n) (.var 9) }
  for (what, size) in sizes do
    say s!"{what}, AC: checkDiseqs of the solver" <| atOp { struct with diseqs := three (diseq 0) (diseq 1) (diseq 2) size, vars := #[a, b, c, a, b, c, a, b, c, a].toPArray' } do
      (private% Lean.Meta.Tactic.Grind.AC.Eq Lean.Meta.Grind.AC.checkDiseqs : ACM Unit)
      return s!"{(← AC.ACM.getStruct).diseqs.toList.length}"
    let denote (s : PHashMap ExprPtr Lean.Grind.AC.Expr) (x : Lean.Expr) (n : Nat) := s.insert { expr := x } (.var n)
    let entries := three (nat 1, Lean.Grind.AC.Expr.var 0) (nat 2, .var 1) (nat 3, .var 2) size
    say s!"{what}, AC: propagateEqs" <| atOp { struct with vars := three a b c size, denoteEntries := entries, denote := denote (denote (denote {} a 0) b 1) c 2 } do
      traces `trace.grind.debug.ac.eq (discard <| ACM.run 0 propagateEqs)

-- the linear search: the assignment so far, and the decisions
open Arith.Linear in
run_meta do
  let int := mkConst ``Int
  let a ← mkFreshExprMVar int (userName := `a)
  for (what, size) in sizes do
    let atStruct (x : LinearM String) := atGoal pure do
      Arith.Linear.modify' fun s => { s with structs := #[{ (default : Struct) with vars := #[a, a, a, a].toPArray', assignment := three 1 2 3 size }] }
      LinearM.run 0 x
    say s!"{what}, linarith: resolveConflict" <| atStruct do
      let case (n : Name) : Case := { c := default, fvarId := ⟨n⟩, saved := default }
      traces `trace.grind.debug.linarith.search.backtrack do
        try
          LinearM.run 0 <| StateRefT'.run' (resolveConflict (.lt { p := .nil, strict := true, h := .notCore a .zero .zero })) { cases := three (case `x) (case `y) (case `z) size, decVars := {} }
        catch _ => return ()

-- the names of a local context that `grind` keeps clear of, and the facts that `show_asserted` shows
run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun _ => withLocalDeclD `y (mkConst ``Nat) fun _ => withLocalDeclD `z (mkConst ``Nat) fun _ => do
    let lctx ← getLCtx
    for (what, size) in sizes do
      say s!"{what}, mkCleanState" do
        let g ← withLCtx { lctx with decls := { lctx.decls with size } } {} (mkFreshExprMVar (mkConst ``True))
        let g' ← mkFreshExprMVar (mkConst ``True)
        GrindM.runAtGoal g'.mvarId! (← mkDefaultParams {}) fun _ => do
          let s ← mkCleanState g.mvarId!
          return s!"{(s.used.fold (init := #[]) fun ns n => ns.push n).qsort Name.lt}"
open Elab Tactic Elab.Tactic.Grind in
run_meta do
  for (what, size) in sizes do
    say s!"{what}, ppAsserted?" do
      let g ← mkFreshExprMVar (mkConst ``True)
      let r ← IO.mkRef ""
      let x : TacticM Unit := do
        discard <| GrindTacticM.runAtGoal g.mvarId! (← mkDefaultParams {}) do
          let goal ← liftGrindM (mkGoalCore (← mkFreshExprMVar (mkConst ``True)).mvarId!)
          setGoals [{ goal with facts := three (decl ``True) (decl ``False) (decl ``Nat) size }]
          let m ← ppAsserted? .true
          r.set (← (m.getD "none").toString)
      discard <| (Tactic.run g.mvarId! x).run'
      r.get
end
