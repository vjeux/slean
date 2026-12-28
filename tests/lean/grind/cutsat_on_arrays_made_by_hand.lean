module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Search
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars
import all Lean.Meta.Tactic.Grind.Main
/-!
spec 002 FR36: `cutsat` asserts constraints, adds a variable and searches in a state one of whose `PersistentArray`s was made by hand: its `size`, `tailOff`
and `shift` right and wrong, its elements in the root, in the tail or in both. What it finds there, what it changes and what it reports is what Lean's own
`get!`, `modify`, `set`, `push`, `pop` and `for` do with such an array. (Not where a place below `tailOff` is missing in the root: `get!` doesn't end there.)
-/
open Lean Meta Grind Arith.Cutsat

meta section

abbrev P := Int.Internal.Linear.Poly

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

def inForms {α : Type} (what : String) (xs : Array α) (f : PArray α → Arith.Cutsat.State) : Array (String × Arith.Cutsat.State) :=
  (forms xs).toArray.map fun (form, a) => (s!"{what} {form}", f a)

def poly : P → String
  | .num k => s!"{k}"
  | .add k x p => s!"{k}x{x}+{poly p}"

def state (s : Arith.Cutsat.State) : List String :=
  let le (c : LeCnstr) := poly c.p
  let bounds (a : PArray (PArray LeCnstr)) := shape (fun cs => s!"({shape le cs})") a
  let numbers (a : PArray (Std.TreeSet Nat)) := shape (fun xs => s!"{xs.toList}") a
  [s!"vars {s.vars.size}", s!"dvds {shape (fun c => (c.map fun c => s!"{c.d}|{poly c.p}").getD "-") s.dvds}", s!"lowers {bounds s.lowers}",
   s!"uppers {bounds s.uppers}", s!"diseqs {shape (fun cs => s!"({shape (fun c => poly c.p) cs})") s.diseqs}",
   s!"elimEqs {shape (fun c => (c.map fun c => poly c.p).getD "-") s.elimEqs} {s.elimStack}", s!"occurs {numbers s.occurs}",
   s!"assignment {shape toString s.assignment}", s!"conflict {s.conflict?.isSome}, splits {s.diseqSplits.toList.length}, before the order {s.vars'.size}"]

def run (s : Arith.Cutsat.State) (x : GoalM Unit) : MetaM Unit := do
  let g ← mkFreshExprMVar (mkConst ``True)
  let params ← mkDefaultParams { ring := false }
  let lines ← GrindM.runAtGoal g.mvarId! params fun goal => do
    let (said, goal) ← (do Arith.Cutsat.modify' fun _ => s; try x; return "" catch e => return s!"{← e.toMessageData.toString}").run goal
    let (lines, _) ← (do return state (← Arith.Cutsat.get')).run goal
    return lines ++ [s!"inconsistent {goal.inconsistent} {said}"]
  for line in lines do IO.println s!"  {line}"

run_meta do
  let int := mkConst ``Int
  let vars ← #[`a, `b, `c, `d].mapM fun n => mkFreshExprMVar int (userName := n)
  let one (x : Nat) (k : Int := 1) (n : Int := 0) : P := .add k x (.num n)
  let two (k : Int) (x : Nat) (l : Int) (y : Nat) (n : Int := 0) : P := .add k x (.add l y (.num n))
  let le (p : P) : LeCnstr := { p, h := .bound (mkConst ``trivial) }
  let ne (p : P) : DiseqCnstr := { p, h := .core0 vars[0]! vars[1]! }
  let eq (p : P) : EqCnstr := { p, h := .core0 vars[0]! vars[1]! }
  let dvd (d : Int) (p : P) : DvdCnstr := { d, p, h := .core (mkConst ``trivial) }
  let lowers : Array (PArray LeCnstr) := #[#[le (one 0 (-1))].toPArray', {}, #[le (two (-1) 2 1 0), le (one 2 (-1) (-3))].toPArray', #[le (two (-2) 3 1 1)].toPArray']
  let uppers : Array (PArray LeCnstr) := #[#[le (one 0 1 (-9))].toPArray', #[le (one 1 1 (-7))].toPArray', #[le (two 3 2 1 1 (-20))].toPArray', {}]
  let diseqs : Array (PArray DiseqCnstr) := #[{}, #[ne (one 1 1 (-3)), ne (two 1 1 1 0 2)].toPArray', {}, #[ne (two 1 3 1 2)].toPArray']
  let dvds : Array (Option DvdCnstr) := #[none, some (dvd 3 (two 1 1 1 0)), none, some (dvd 4 (two 2 3 1 2 1))]
  let elimEqs : Array (Option EqCnstr) := (Array.replicate 4 none)
  let occurs : Array (Std.TreeSet Nat) := #[.ofList [1, 2], .ofList [2, 3], .ofList [3], {}]
  let start : Arith.Cutsat.State := {
    vars := vars.toPArray', varMap := vars.zipIdx.foldl (fun m (e, i) => m.insert ⟨e⟩ i) {}, dvds := dvds.toPArray', lowers := lowers.toPArray'
    uppers := uppers.toPArray', diseqs := diseqs.toPArray', elimEqs := elimEqs.toPArray', «occurs» := occurs.toPArray' }
  let values : Array Rat := #[2, 1/2, 0, 5]
  let mut states : Array (String × Arith.Cutsat.State) := #[]
  states := states ++ inForms "lowers" lowers fun a => { start with lowers := a }
  states := states ++ inForms "uppers" uppers fun a => { start with uppers := a }
  states := states ++ inForms "diseqs" diseqs fun a => { start with diseqs := a }
  states := states ++ inForms "dvds" dvds fun a => { start with dvds := a }
  states := states ++ inForms "elimEqs" elimEqs fun a => { start with elimEqs := a }
  states := states ++ inForms "occurs" occurs fun a => { start with «occurs» := a }
  -- (not where `size` says more than there are: `shrink` pops such an array for ever)
  let values := inForms "assignment" values fun a => { start with «assignment» := a }
  states := states ++ values.filter fun (what, _) => !what.endsWith "size 5" && !what.endsWith "size 4"
  let ofC := #[le (one 2 (-1) (-3)), le (two (-1) 2 1 0), le (one 2 (-1) (-2)), le (one 2 (-1) (-1))]
  states := states ++ inForms "lowers of c" ofC fun a => { start with lowers := (lowers.set! 2 a).toPArray' }
  let steps : List (String × GoalM Unit) := [
    ("a lower bound", (le (two (-1) 2 1 1 5)).assert), ("an upper bound that makes an equation", (le (one 2 1 3)).assert),
    ("a disequality", (ne (two 1 3 (-1) 0)).assert), ("a disequality that refines a bound", (ne (one 2 1 3)).assert),
    ("a divisibility", (dvd 6 (two 1 1 5 0 1)).assert), ("an equation", (eq (two 1 2 (-1) 0 1)).assert),
    ("an equation without a unit", (eq (two 2 1 3 0 (-7))).assert),
    ("a variable, and its bound", do let x ← mkVar (← Sym.shareCommon (← mkFreshExprMVar int)); (le (two (-1) x 1 0)).assert),
    ("the search", do discard <| Arith.Cutsat.check), ("two equations and the search", do (eq (two 1 2 (-1) 0 1)).assert; (eq (one 0 1 (-4))).assert; discard <| Arith.Cutsat.check),
    ("from b on", do resetAssignmentFrom 1; Arith.Cutsat.checkInvariants), ("another order", reorderVars)]
  for (what, s) in states do
    for (step, x) in steps do
      IO.println s!"{what}: {step}"
      run s x
end
