module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Linear.Search
import all Lean.Meta.Tactic.Grind.Arith.Linear.Util
import all Lean.Meta.Tactic.Grind.Arith.Linear.StructId
import all Lean.Meta.Tactic.Grind.Arith.Linear.Inv
import all Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq
import all Lean.Meta.Tactic.Grind.Main
/-!
spec 002 FR36: `cutsat_on_arrays_made_by_hand.lean` for `grind`'s linear solver. Each step has a limit of heartbeats of its own: a search with fewer
values than `size` says may have no end, and it says so then, and the next step is asked.
-/
open Lean Meta Grind Arith.Linear

meta section

abbrev P := Linarith.Poly

/-- `xs` in each of these forms. -/
def forms {α : Type} (xs : Array α) : List (String × PArray α) :=
  let p := xs.toPArray'
  let root := .node #[.leaf xs]
  [("right", p)] ++ [0, 1, 3, 5].map (fun size => (s!"size {size}", { p with size })) ++
  [("in the root", { root, tail := #[], size := xs.size, shift := 5, tailOff := xs.size }),
   ("in the root, size 0", { root, tail := #[], size := 0, shift := 5, tailOff := 32 }),
   ("in the root, tailOff 0", { root, tail := #[], size := xs.size, shift := 5, tailOff := 0 }),
   ("a leaf for a root", { root := .leaf xs, tail := #[], size := xs.size, shift := 5, tailOff := xs.size }),
   ("in both", { p with root }), ("none", {}), ("none, size 4", { size := 4 })]

/-- An array as it is, with all its fields. -/
partial def shape {α : Type} (f : α → String) (a : PArray α) : String :=
  let rec node : PersistentArrayNode α → String
    | .node cs => s!"<{", ".intercalate (cs.map node).toList}>"
    | .leaf xs => s!"[{", ".intercalate (xs.map f).toList}]"
  s!"{node a.root} [{", ".intercalate (a.tail.map f).toList}] {a.size} {a.shift} {a.tailOff}"

def inForms {α : Type} (what : String) (xs : Array α) (f : PArray α → Struct) : Array (String × Struct) :=
  (forms xs).toArray.map fun (form, a) => (s!"{what} {form}", f a)

def poly : P → String
  | .nil => "0"
  | .add k x p => s!"{k}x{x}+{poly p}"

def state (s : Struct) : List String :=
  let le (c : IneqCnstr) := poly c.p ++ (if c.strict then "<" else "")
  let bounds (a : PArray (PArray IneqCnstr)) := shape (fun cs => s!"({shape le cs})") a
  let numbers (a : PArray (Std.TreeSet Nat)) := shape (fun xs => s!"{xs.toList}") a
  [s!"vars {s.vars.size}", s!"lowers {bounds s.lowers}", s!"uppers {bounds s.uppers}",
   s!"diseqs {shape (fun cs => s!"({shape (fun c => poly c.p) cs})") s.diseqs}",
   s!"elimEqs {shape (fun c => (c.map fun c => poly c.p).getD "-") s.elimEqs} {s.elimStack}", s!"occurs {numbers s.occurs}",
   s!"assignment {shape toString s.assignment}", s!"conflict {s.conflict?.isSome}, splits {s.diseqSplits.toList.length}, steps {s.caseSplits}"]

def run (s : Struct) (x : LinearM Unit) : MetaM Unit := do
  let g ← mkFreshExprMVar (mkConst ``True)
  let params ← mkDefaultParams { ring := false }
  let lines ← GrindM.runAtGoal g.mvarId! params fun goal => do
    let (said, goal) ← (do
      Arith.Linear.modify' fun st => { st with structs := #[s] }
      try LinearM.run 0 x; return "" catch e => return s!"{← e.toMessageData.toString}").run goal
    let (lines, _) ← (do return state (← Arith.Linear.get').structs[0]!).run goal
    return lines ++ [s!"inconsistent {goal.inconsistent} {said}"]
  for line in lines do IO.println s!"  {line}"

set_option maxHeartbeats 0 in
run_meta do
  let int := mkConst ``Int
  let vars ← #[`a, `b, `c, `d].mapM fun n => mkFreshExprMVar int (userName := n)
  let one (x : Nat) (k : Int := 1) : P := .add k x .nil
  let two (k : Int) (x : Nat) (l : Int) (y : Nat) : P := .add k x (.add l y .nil)
  let lt (p : P) (strict := true) : IneqCnstr := { p, strict, h := .notCore vars[0]! .zero .zero }
  let ne (p : P) : DiseqCnstr := { p, h := .core vars[0]! vars[1]! .zero .zero }
  let eq (p : P) : EqCnstr := { p, h := .core vars[0]! vars[1]! .zero .zero }
  let lowers : Array (PArray IneqCnstr) := #[#[lt (one 0 (-1))].toPArray', {}, #[lt (two (-1) 2 1 0), lt (one 2 (-1)) false].toPArray', #[lt (two (-2) 3 1 1)].toPArray']
  let uppers : Array (PArray IneqCnstr) := #[#[].toPArray', #[lt (two 1 1 (-9) 0)].toPArray', #[lt (two 3 2 (-7) 1) false].toPArray', {}]
  let diseqs : Array (PArray DiseqCnstr) := #[{}, #[ne (one 1), ne (two 1 1 2 0)].toPArray', {}, #[ne (two 1 3 1 2)].toPArray']
  let elimEqs : Array (Option EqCnstr) := (Array.replicate 4 none)
  let occurs : Array (Std.TreeSet Nat) := #[.ofList [1, 2], .ofList [2, 3], .ofList [3], {}]
  let some' := some (mkConst ``True)
  let start : Struct := { (default : Struct) with
    type := int, u := .zero, isLinearInst? := some', leInst? := some', ltInst? := some', isPreorderInst? := some', orderedAddInst? := some', noNatDivInst? := some', lawfulOrderLTInst? := some'
    vars := vars.toPArray', varMap := vars.zipIdx.foldl (fun m (e, i) => m.insert ⟨e⟩ i) {}, lowers := lowers.toPArray'
    uppers := uppers.toPArray', diseqs := diseqs.toPArray', elimEqs := elimEqs.toPArray', «occurs» := occurs.toPArray' }
  let values : Array Rat := #[2, 1/2, 0, 5]
  let mut states : Array (String × Struct) := #[]
  states := states ++ inForms "lowers" lowers fun a => { start with lowers := a }
  states := states ++ inForms "uppers" uppers fun a => { start with uppers := a }
  states := states ++ inForms "diseqs" diseqs fun a => { start with diseqs := a }
  states := states ++ inForms "elimEqs" elimEqs fun a => { start with elimEqs := a }
  states := states ++ inForms "occurs" occurs fun a => { start with «occurs» := a }
  -- (not where `size` says more than there are: `shrink` pops such an array for ever)
  let values := inForms "assignment" values fun a => { start with «assignment» := a }
  states := states ++ values.filter fun (what, _) => !what.endsWith "size 5" && !what.endsWith "size 4"
  let ofC := #[lt (one 2 (-1)), lt (two (-1) 2 1 0), lt (two (-1) 2 2 0) false, lt (two (-1) 2 1 1)]
  states := states ++ inForms "lowers of c" ofC fun a => { start with lowers := (lowers.set! 2 a).toPArray' }
  let steps : List (String × LinearM Unit) := [
    ("a lower bound", (lt (two (-1) 2 1 1)).assert), ("an upper bound", (lt (two 1 2 (-5) 1) false).assert),
    ("a disequality", (ne (two 1 3 (-1) 0)).assert), ("an equation", (eq (two 1 2 (-1) 0)).assert),
    ("an equation without a unit", (eq (two 2 1 3 0)).assert),
    ("a variable, and its bound", do let x ← mkVar (← Sym.shareCommon (← mkFreshExprMVar int)); (lt (two (-1) x 1 0)).assert),
    ("the search", do discard <| Arith.Linear.check), ("two equations and the search", do (eq (two 1 2 (-1) 0)).assert; (eq (two 1 1 1 0)).assert; discard <| Arith.Linear.check),
    ("from b on", do resetAssignmentFrom 1), ("invariants", checkStructInvs)]
  for (what, s) in states do
    for (step, x) in steps do
      IO.println s!"{what}: {step}"
      withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) do
        tryCatchRuntimeEx (run s x) fun e => do
          unless e.isMaxHeartbeat do throw e
          IO.println "  no end"
end
