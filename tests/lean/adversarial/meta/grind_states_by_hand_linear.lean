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
/-!
spec 002 FR36: `grind_states_by_hand_cutsat.lean` for `linarith`'s state.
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

open Arith.Linear in
def tried (x : LinearM Unit) : LinearM String := do try x; return "right" catch _ => return "wrong"
open Arith.Linear in
run_meta do
  let vars ← #[`a, `b, `c, `d].mapM fun n => mkFreshExprMVar int (userName := n)
  let var (x : Nat) (k : Int := 1) : Linarith.Poly := .add k x .nil
  let le (p : Linarith.Poly) : IneqCnstr := { p, strict := true, h := .notCore vars[0]! .zero .zero }
  let ne (p : Linarith.Poly) : DiseqCnstr := { p, h := .core vars[0]! vars[1]! .zero .zero }
  let none' {α : Type} : PArray (Option α) := (Array.replicate 4 none).toPArray'
  let empty' {α : Type} (x : α) : PArray α := (Array.replicate 4 x).toPArray'
  let struct : Struct := {
    (default : Struct) with
    vars := vars.toPArray', varMap := vars.zipIdx.foldl (fun m (e, i) => m.insert ⟨e⟩ i) {}, lowers := empty' {}, uppers := empty' {}
    diseqs := empty' {}, elimEqs := none', «occurs» := empty' {} }
  let run (s : Struct) (x : LinearM String) := atGoal do Arith.Linear.modify' fun st => { st with structs := #[s] }; LinearM.run 0 x
  let rats : Array Rat := #[1, 2, 3, 4]
  for (what, a) in forms rats do
    let s := { struct with «assignment» := a }
    say s!"linarith, {what}, eval?" <| run s do return s!"{← [var 0, .add 3 2 (.add 5 1 .nil), var 4, var 40, .nil].mapM (·.eval?)}"
    say s!"linarith, {what}, satisfied" <| run s do return s!"{← (le (var 1)).satisfied} {← (ne (var 4)).satisfied} {← (ne (var 1 0)).satisfied}"
    say s!"linarith, {what}, getAssignment?" <| run s do return s!"{(vars.map (getAssignment? s ·))}"
    say s!"linarith, {what}, resetAssignmentFrom" <| run s do resetAssignmentFrom 2; return s!"{(← getStruct).«assignment».size}"
    say s!"linarith, {what}, hasAssignment" <| run s do return s!"{← hasAssignment}"
  let sets : Array (Std.TreeSet Nat) := #[{}, .ofList [1], .ofList [2, 3], {}]
  for (what, a) in forms sets do
    say s!"linarith, {what}, addOcc" <| run { struct with «occurs» := a } do
      let mut r := #[]
      for x in [0, 1, 3, 4, 40] do addOcc x 7; r := r.push (shape nats (← getStruct).«occurs»)
      return s!"{r}"
  let bounds : Array (PArray IneqCnstr) := (Array.range 4).map fun i => #[le (var i), le (var i 2)].toPArray'
  for (what, a) in forms bounds do
    let s := { struct with lowers := a, uppers := a }
    let pp (a : PArray (PArray IneqCnstr)) := shape (fun cs => s!"{cs.size}") a
    say s!"linarith, {what}, assert a bound" <| run s do
      let mut r := #[]
      for x in [0, 3] do (le (var x 1)).assert; (le (var x (-1))).assert; r := r.push (pp (← getStruct).lowers ++ pp (← getStruct).uppers)
      return s!"{r}"
    say s!"linarith, {what}, addZeroLtOne" <| run s do addZeroLtOne 1; let a := pp (← getStruct).lowers; addZeroLtOne 40; return s!"{a} {pp (← getStruct).lowers}"
    say s!"linarith, {what}, bounds" <| run s do return s!"{(← getBestLower? 1).isSome} {(← getBestUpper? 3).isSome}"
    say s!"linarith, {what}, invariants" <| run s do let r ← tried checkLowers; let r' ← tried checkUppers; return s!"{r} {r'}"
  let diseqs : Array (PArray DiseqCnstr) := (Array.range 4).map fun i => #[ne (var i), ne (var i 2)].toPArray'
  for (what, a) in forms diseqs do
    let s := { struct with diseqs := a }
    let pp (a : PArray (PArray DiseqCnstr)) := shape (fun cs => s!"{cs.size}") a
    say s!"linarith, {what}, assert a disequality" <| run s do (ne (var 1 3)).assert; (ne (var 3 5)).assert; return pp (← getStruct).diseqs
    say s!"linarith, {what}, addZeroNeOne" <| run s do addZeroNeOne 1; let a := pp (← getStruct).diseqs; addZeroNeOne 40; return s!"{a} {pp (← getStruct).diseqs}"
    say s!"linarith, {what}, invariant" <| run s do let r ← tried checkDiseqCnstrs; return r
  for (what, a) in forms vars do
    let s := { struct with vars := a }
    say s!"linarith, {what}, vars" <| run s do let r ← tried checkVars; let vs ← [0, 3, 4, 40].mapM getVar; let x ← mkVar (← mkFreshExprMVar int); return s!"{vs} {r} {x} {(← getStruct).vars.size}"
  let cases : Array Case := #[`x, `y, `z].map fun n => { c := ne (var 0), fvarId := ⟨n⟩, saved := { struct with id := n.toString.length + 40 } }
  for (what, a) in forms cases do
    if what != "size 5" then say s!"linarith, {what}, findCase" <| run struct do let (c, s) ← (findCase (FVarIdSet.ofList [⟨`x⟩])).run { cases := a }; return s!"{c.fvarId.name} {s.cases.size}"
    say s!"linarith, {what}, resetDecisionStack" <| run struct do discard <| resetDecisionStack.run { cases := a }; return s!"{(← getStruct).id}"
  let elim : Array (Option EqCnstr) := #[some { p := .add 1 0 .nil, h := .core vars[0]! vars[1]! .zero .zero }, none, some { p := .add 2 2 (.add 1 0 .nil), h := .core vars[0]! vars[1]! .zero .zero }, none]
  for (what, a) in forms elim do
    say s!"linarith, {what}, assignElimVars" <| run { struct with elimEqs := a, elimStack := [2, 0], «assignment» := rats.toPArray' } do discard <| assignElimVars.run {}; return s!"{(← getStruct).«assignment».toList}"
    say s!"linarith, {what}, eliminated" <| run { struct with elimEqs := a } do return s!"{← [0, 1, 2, 4].mapM eliminated}"
end
