module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Search
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars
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
spec 002 FR36: a state of `grind`'s solvers whose `PersistentArray`s are made by hand: `size`, `tailOff` and `shift` right and wrong, elements in the root
and in the tail. `xs[i]!` and `xs[i]` are asked of `size` first, and `modify`, `set` and `get!` never: they go by `tailOff` and `shift`. Here: cutsat.
-/
open Lean Meta Grind

meta section

/-- the array `xs` in each of these forms. (Not those where a place below `tailOff` is missing in the root: `get!` doesn't end there, in Lean either.) -/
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

open Arith.Cutsat in
run_meta do
  let vars ← #[`a, `b, `c, `d].mapM fun n => mkFreshExprMVar int (userName := n)
  let var (x : Nat) (k : Int := 1) (n : Int := 0) : Int.Internal.Linear.Poly := .add k x (.num n)
  let le (p : Int.Internal.Linear.Poly) : LeCnstr := { p, h := .bound (mkConst ``trivial) }
  let ne (p : Int.Internal.Linear.Poly) : DiseqCnstr := { p, h := .core0 vars[0]! vars[1]! }
  let eq (p : Int.Internal.Linear.Poly) : EqCnstr := { p, h := .core0 vars[0]! vars[1]! }
  let none' {α : Type} : PArray (Option α) := (Array.replicate 4 none).toPArray'
  let empty' {α : Type} (x : α) : PArray α := (Array.replicate 4 x).toPArray'
  let state : Arith.Cutsat.State := {
    vars := vars.toPArray', varMap := vars.zipIdx.foldl (fun m (e, i) => m.insert ⟨e⟩ i) {}, dvds := none', lowers := empty' {}, uppers := empty' {}
    diseqs := empty' {}, elimEqs := none', «occurs» := empty' {} }
  let run (s : Arith.Cutsat.State) (x : GoalM String) := atGoal do modify' fun _ => s; x
  let rats : Array Rat := #[1, 2, 3, 4]
  for (what, a) in forms rats do
    let s := { state with «assignment» := a }
    say s!"cutsat, {what}, eval?" <| run s do return s!"{← [var 0, var 3 2 5, var 4, var 40, .num 7].mapM (·.eval?)}"
  for (what, a) in forms rats do
    let s := { state with «assignment» := a }
    say s!"cutsat, {what}, resetAssignmentFrom" <| run s do resetAssignmentFrom 2; return s!"{(← get').«assignment».size}"
    say s!"cutsat, {what}, getAssignment?" <| run s do
      let e ← Sym.shareCommon (← mkFreshExprMVar int)
      internalize e 0
      modify' fun s => { s with varMap := ({} : PHashMap ExprPtr Int.Internal.Linear.Var).insert ⟨e⟩ 1 }
      cutsatExt.markTerm e
      return s!"{← getAssignment? (← get) e}"
    say s!"cutsat, {what}, assignment" <| run s do
      let r ← try setAssignment 4 9; pure "set" catch _ => pure "out of order"
      return s!"{r} {← hasAssignment} {shape toString (← get').«assignment»}"
  let sets : Array (Std.TreeSet Nat) := #[{}, .ofList [1], .ofList [2, 3], {}]
  for (what, a) in forms sets do
    say s!"cutsat, {what}, addOcc" <| run { state with «occurs» := a } do
      let mut r := #[]
      for x in [0, 1, 3, 4, 40] do addOcc x 7; r := r.push (shape nats (← get').«occurs»)
      return s!"{r}"
    say s!"cutsat, {what}, updateOccs" <| run { state with «occurs» := a } do updateOccs 1 2 (eq (var 2)); return shape nats (← get').«occurs»
  let bounds : Array (PArray LeCnstr) := (Array.range 4).map fun i => #[le (var i), le (var i 1 4)].toPArray'
  let pp (cs : PArray LeCnstr) := s!"{cs.size}"
  for (what, a) in forms bounds do
    say s!"cutsat, {what}, assert a bound" <| run { state with uppers := a, lowers := a } do
      let mut r := #[]
      for x in [0, 3] do (le (var x 1 77)).assert; (le (var x (-1) 78)).assert; r := r.push (shape pp (← get').uppers ++ shape pp (← get').lowers)
      return s!"{r}"
    say s!"cutsat, {what}, erase a bound" <| run { state with uppers := a, lowers := a } do (le (var 1)).erase; return shape pp (← get').uppers
    say s!"cutsat, {what}, invariants" <| run { state with uppers := a, lowers := a } do checkLowers; checkUppers; return "right"
    say s!"cutsat, {what}, reorderVars" <| run { state with uppers := a, lowers := a, dvds := (Array.replicate 4 none).toPArray' } do reorderVars; return s!"{shape pp (← get').uppers} {(← get').vars.toList}"
  let diseqs : Array (PArray DiseqCnstr) := (Array.range 4).map fun i => #[ne (var i), ne (var i 1 4)].toPArray'
  for (what, a) in forms diseqs do
    say s!"cutsat, {what}, assert a disequality" <| run { state with diseqs := a } do
      (ne (var 1 1 77)).assert; (ne (var 3 1 78)).assert; return shape (fun cs => s!"{cs.size}") (← get').diseqs
    say s!"cutsat, {what}, refineWithDiseq" <| run { state with diseqs := a } do let c ← refineWithDiseq (le (var 1)); return s!"{← (← c.pp).toString} {shape (fun cs => s!"{cs.size}") (← get').diseqs}"
  for (what, a) in forms vars do
    let s := { state with vars := a }
    say s!"cutsat, {what}, vars" <| run s do
      let vs ← [0, 3, 4, 40].mapM getVar; let r ← try checkVars; pure "right" catch _ => pure "wrong"
      let e ← mkFreshExprMVar int; let x ← mkVar e
      return s!"{vs} {r} {x} {(← get').vars.size}"
    say s!"cutsat, {what}, reorderVars" <| run s do reorderVars; return s!"{shape toString (← get').vars}"
  let cases : Array Case := #[`x, `y, `z].map fun n => { kind := .diseq (ne (var 0)), fvarId := ⟨n⟩, saved := { state with steps := n.toString.length } }
  for (what, a) in forms cases do
    -- (official Lean doesn't end where `size` says more than there is)
    if what != "size 5" then say s!"cutsat, {what}, findCase" <| run state do
      let (c, s) ← (findCase (FVarIdSet.ofList [⟨`x⟩])).run .rat |>.run { cases := a }
      return s!"{c.fvarId.name} {s.cases.size}"
    say s!"cutsat, {what}, resetDecisionStack" <| run state do discard <| resetDecisionStack.run .rat |>.run { cases := a }; return s!"{(← get').steps}"
end
