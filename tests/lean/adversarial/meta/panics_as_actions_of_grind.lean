module
public meta import Lean
import all Lean.Meta.Tactic.Grind.AC.Eq
import all Lean.Meta.Tactic.Grind.AC.Inv
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.Search
import all Lean.Meta.Tactic.Grind.Arith.Linear.Inv
import all Lean.Meta.Tactic.Grind.Arith.Linear.Proof
import all Lean.Meta.Tactic.Grind.Core
import all Lean.Meta.Tactic.Grind.EMatch
import all Lean.Meta.Tactic.Grind.EMatchAction
import all Lean.Meta.Tactic.Grind.Inv
import all Lean.Meta.Tactic.Grind.Order.Internalize
import all Lean.Meta.Tactic.Grind.Proof
import all Lean.Meta.Tactic.Grind.Types
/-!
spec 002 FR36: `assert!`, `unreachable!` and `panic!` as an action of `grind`. What comes then is the default of the action's type: `GoalM`'s is an
error ("<GoalM action default value>"), and so is that of a monad of readers over it. A monad with a state of its own (`EMatch.M`) goes on with the
default of the value, and `OptionT` has no value then. Each function here gets a goal that `grind` never makes: congruences without a reason, nodes
that aren't their class's root, equations out of order, and theorems whose patterns don't fit.
-/
open Lean Meta Grind
meta section

/-- `x` in `grind`'s monad, at a goal `True` -/
def atGoal {α : Type} (show' : α → MetaM String) (x : GoalM α) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  try
    let r ← GrindM.runAtGoal g.mvarId! (← mkDefaultParams {}) fun goal => return (← x.run goal).1
    show' r
  catch e => return s!"error: {repr (← e.toMessageData.toString)}"
def unit (_ : Unit) : MetaM String := return "goes on"
def expr (e : Expr) : MetaM String := return s!"{e}"
def say (what : String) (x : MetaM String) : MetaM Unit := do IO.println s!"{what}: {← x}"
/-- an expression that `grind` hasn't met -/
def ex (n : Nat) : Expr := mkConst (.num `e n)
axiom f : Nat → Nat
axiom g : Nat → Nat → Nat
axiom p : Prop
axiom q : Prop
def nat (n : Nat) : Expr := mkRawNatLit n
def eq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
/-- The terms that `grind` knows here. It goes by a term's object, and a constant can be one object to the interpreter and another one to compiled code: so a test makes them once,
out of a number that isn't known before it runs, and hands them on. -/
structure Terms where
  (zero one fa ga faga zeroOne pq f g : Expr)
def terms : MetaM Terms := do
  let n ← (← IO.mkRef 0).get
  let (zero, one) := (nat n, nat (n + 1))
  let (fa, ga) := (mkApp (mkConst ``f) zero, mkApp2 (mkConst ``g) zero one)
  return { zero, one, fa, ga, faga := eq fa ga, zeroOne := eq zero one, pq := .forallE `h (mkConst ``p) (mkConst ``q) .default, f := mkConst ``f, g := mkConst ``g }
def known (t : Terms) : GoalM Unit := do
  for e in [t.fa, t.ga, t.zero, t.one, t.faga, t.zeroOne, t.pq, t.f, t.g] do internalize e 0
/-- `a` equal to `b`, without a proof -/
def linked (a b : Expr) (proof? : Option Expr) : GoalM Unit := do
  setENode a { (← getENode a) with target? := some b, proof?, root := b }

/-! `grind`'s checks of its own state, under `grind.debug` -/
def checks (what : String) (x : Terms → GoalM Unit) (expensive := true) : MetaM Unit := do
  let t ← terms
  withOptions (·.setBool `grind.debug true) <| say s!"checkInvariants, {what}" <| atGoal unit do known t; x t; Grind.checkInvariants expensive
run_meta do
  checks "a right state" fun _ => pure ()
  checks "not a parent" fun t => registerParent t.ga t.fa
  checks "a parent of a node that isn't a root" fun t => do linked t.zero t.one none; modify fun s => { s with congrTable := {} }
  checks "another size" fun t => do setENode t.fa { (← getENode t.fa) with size := 3 }
  checks "another next one" fun t => do setENode t.fa { (← getENode t.fa) with next := t.ga }
  checks "another congruence root" fun t => do setENode t.fa { (← getENode t.fa) with congr := t.ga }

/-! The solvers' checks of their own states -/
/-- the solver's state made wrong by `x`, then its `checkInvariants` -/
def solver (what : String) (x : GoalM Unit) (inv : GoalM Unit) : MetaM Unit :=
  withOptions (·.setBool `grind.debug true) <| say what <| atGoal unit do x; inv
def linearStruct (s : Arith.Linear.Struct → Arith.Linear.Struct) : GoalM Unit :=
  Arith.Linear.modify' fun st => { st with structs := #[s { (default : Arith.Linear.Struct) with id := 0 }] }
def acStruct (s : AC.Struct → AC.Struct) : GoalM Unit :=
  AC.modify' fun st => { st with structs := #[s { (default : AC.Struct) with id := 0 }] }
open Arith.Linear Lean.Grind.Linarith in
run_meta do
  let one (what : String) (s : Struct → Struct) : MetaM Unit := solver s!"linear, {what}" (linearStruct s) Arith.Linear.checkInvariants
  for x in [0, 1] do one s!"varMap {x}" fun s => { s with vars := #[ex 0].toPArray', varMap := s.varMap.insert { expr := ex 1 } x }
  for (what, p) in [("0", Poly.nil), ("0*x0", .add 0 0 .nil), ("x0 + x1", .add 1 0 (.add 1 1 .nil)), ("x1", .add 1 1 .nil), ("x0", .add 1 0 .nil), ("-x0", .add (-1) 0 .nil)] do
    let c : IneqCnstr := { p, h := .core (ex 0) .zero .zero, strict := false }
    let vars (s : Struct) : Struct := { s with vars := #[ex 0].toPArray', varMap := s.varMap.insert { expr := ex 0 } 0, lowers := #[{}].toPArray', uppers := #[{}].toPArray', diseqs := #[{}].toPArray' }
    one s!"a lower bound {what}" fun s => { vars s with lowers := #[#[c].toPArray'].toPArray' }
    one s!"an upper bound {what}" fun s => { vars s with uppers := #[#[c].toPArray'].toPArray' }
    one s!"no lower bounds for a variable, {what}" fun s => { vars s with lowers := {}, uppers := #[#[c].toPArray'].toPArray' }
    say s!"linear {what}: propagateImpEq" (atGoal unit do linearStruct id; Arith.Linear.LinearM.run 0 (propagateImpEq { p, h := .core (ex 0) (ex 1) .zero .zero }))
open AC in
run_meta do
  let one (what : String) (s : Struct → Struct) : MetaM Unit := solver s!"ac, {what}" (acStruct s) AC.checkInvariants
  for x in [0, 1] do one s!"varMap {x}" fun s => { s with vars := #[ex 0].toPArray', varMap := s.varMap.insert { expr := ex 1 } x }
  one "no varMap" fun s => { s with vars := #[ex 0].toPArray' }
  let v (x : Nat) : Seq := .var x
  let c (a b : Seq) : EqCnstr := { lhs := a, rhs := b, h := default, id := 0 }
  for comm in [none, some (mkConst `comm)] do
    let set (s : Struct) : Struct := { s with commInst? := comm, neutral? := some (ex 9), neutralInst? := some (ex 9), idempotentInst? := some (ex 8) }
    for (what, s) in [("0", v 0), ("1", v 1), ("0 1", .cons 0 (v 1)), ("1 0", .cons 1 (v 0)), ("1 1", .cons 1 (v 1)), ("1 2", .cons 1 (v 2))] do
      one s!"{comm.isSome} {what} in the basis" fun st => { set st with basis := [c s (v 1)] }
      one s!"{comm.isSome} {what} on the right" fun st => { set st with basis := [c (.cons 1 (.cons 2 (v 3))) s] }
      one s!"{comm.isSome} {what} in the queue" fun st => { set st with queue := st.queue.insert (c s (v 1)) }
/-! `AC.check` with an equation whose sides overlap one in the basis that isn't simplified -/
open AC in
run_meta do
  let v (x : Nat) : Seq := .var x
  let c (a b : Seq) (id : Nat) : EqCnstr := { lhs := a, rhs := b, h := default, id }
  for debug in [false, true] do for comm in [none, some (mkConst `comm)] do
    for (what, l, r) in [("the same", Seq.cons 1 (v 2), v 0), ("another", .cons 2 (v 3), v 0)] do
      withOptions (·.setBool `grind.debug debug) <| say s!"AC.check {debug} {comm.isSome} {what}" <| atGoal unit do
        acStruct fun s => { s with commInst? := comm, vars := #[ex 0, ex 1, ex 2, ex 3].toPArray', varMap := [0, 1, 2, 3].foldl (fun m i => m.insert { expr := ex i } i) s.varMap, recheck := true, queue := s.queue.insert (c (.cons 1 (v 2)) (v 0) 1), basis := [c l r 0] }
        discard <| AC.check
/-! Proofs of equalities that don't hold, through `mkEqProof` and `mkHEqProof` -/
/-- `a` and `b` in one class without a reason, with that proof between them -/
def joined (a b : Expr) (proof? : Option Expr) (target := true) : GoalM Unit := do
  setENode a { (← getENode a) with target? := if target then some b else none, proof?, root := b, next := b }
run_meta do
  let its ← terms
  let known := known its
  let all := [("f 0", its.fa), ("g 0 1", its.ga), ("f 0 = g 0 1", its.faga), ("0 = 1", its.zeroOne), ("p → q", its.pq), ("p", mkConst ``p)]
  for (s, a) in all do for (t, b) in all do
    say s!"{s}, {t}: mkEqCongrProof" (atGoal expr do known; mkEqCongrProof a b)
    say s!"{s}, {t}: mkEqCongrSymmProof" (atGoal expr do known; mkEqCongrSymmProof a b)
    unless s == "p" || t == "p" do for heq in [false, true] do
      let mk := if heq then mkHEqProofImpl a b else mkEqProofImpl a b
      say s!"{s}, {t} {heq}: not in one class" (atGoal expr do known; mk)
      for (h, proof?) in [("no proof", none), ("h", some (mkConst `h)), ("congruent", some congrPlaceholderProof), ("congruent the other way", some eqCongrSymmPlaceholderProof)] do
        say s!"{s}, {t} {heq}: {h}" (atGoal expr do known; joined a b proof?; mk)
      say s!"{s}, {t} {heq}: one root, no way" (atGoal expr do known; joined a b none false; mk)
  -- functions of functions, whose applications are congruent argument by argument
  for (s, a, b) in [("two arguments and one", its.ga, its.fa), ("one and two", its.fa, its.ga)] do
    say s!"{s}, funCC" (atGoal expr do known; joined a b (some congrPlaceholderProof); setENode a { (← getENode a) with funCC := true }; mkEqProofImpl a b)

/-! `cutsat`'s search with a conflict that no case split is part of, and its checks -/
open Arith.Cutsat Int.Internal.Linear in
run_meta do
  for (what, p) in [("1", Poly.num 1), ("0*x0", .add 0 0 (.num 0)), ("x0 + x1", .add 1 0 (.add 1 1 (.num 0))), ("x1 + x0", .add 1 1 (.add 1 0 (.num 0))), ("x1", .add 1 1 (.num 0)), ("x0", .add 1 0 (.num 0))] do
    let dvd : DvdCnstr := { d := 1, p, h := .core (ex 0) }
    let le : LeCnstr := { p, h := .core (ex 0) }
    let eq : EqCnstr := { p, h := .core0 (ex 0) (ex 1) }
    let vars (s : Arith.Cutsat.State) : Arith.Cutsat.State := { s with vars := #[ex 0].toPArray', varMap := s.varMap.insert { expr := ex 0 } 0, dvds := #[none].toPArray', lowers := #[{}].toPArray', uppers := #[{}].toPArray', diseqs := #[{}].toPArray', elimEqs := #[none].toPArray', occurs := #[{}].toPArray' }
    let one (what' : String) (s : Arith.Cutsat.State → Arith.Cutsat.State) : MetaM Unit := say s!"cutsat {what}: {what'}" (atGoal unit do modify' (fun s' => s (vars s')); Arith.Cutsat.checkInvariants)
    one "a right state" id
    one "a lower bound" fun s => { s with lowers := #[#[le].toPArray'].toPArray' }
    one "an upper bound" fun s => { s with uppers := #[#[le].toPArray'].toPArray' }
    one "a divisibility" fun s => { s with dvds := #[some dvd].toPArray' }
    one "an eliminated variable" fun s => { s with elimEqs := #[some eq].toPArray' }
    for x in [0, 1] do say s!"cutsat {what}: checkCnstrOf {x}" (atGoal unit do modify' vars; p.checkCnstrOf x)
  let node : ENode := { (default : ENode) with self := ex 0, root := ex 1 }
  for (what, n) in [("another root", node), ("its own root", { node with root := node.self })] do
    let r ← (getCutsatAssignment? default n).toBaseIO
    IO.println s!"getCutsatAssignment?, {what}: {match r with | .ok a => toString a.isSome | .error e => s!"error: {e}"}"
  for x in [0, 1] do
    say s!"cutsat {x}: checkVars" (atGoal unit do modify' (fun s => { s with vars := #[ex 0].toPArray', varMap := s.varMap.insert { expr := ex 1 } x }); checkVars)
    say s!"cutsat {x}: checkElimStack" (atGoal unit do modify' (fun s => { s with elimStack := [x] }); checkElimStack)

/-! A way from a term to its root that ends before it does, and from the other side; functions with other numbers of arguments -/
axiom h2 : (Nat → Nat) → Nat → Nat
axiom k1 : Nat → Nat → Nat
axiom fn : Nat → Nat → Nat
axiom k4 : Nat → (Nat → Nat) → Nat
run_meta do
  let its ← terms
  let { zero, one, fa, ga, f, .. } := its
  let (big, app2, app2', app2'') := (mkApp2 (mkConst ``h2) f zero, mkApp2 (mkConst ``k1) zero one, mkApp2 (mkConst ``fn) zero one, mkApp2 (mkConst ``k4) zero f)
  let pairs := [("k1 0 1, fn 0 1", app2, app2'), ("g 0 1, k1 0 1", ga, app2), ("f 0, h2 f 0", fa, big), ("h2 f 0, f 0", big, fa), ("f 0, k4 0 f", fa, app2''), ("k4 0 f, f 0", app2'', fa)]
  for (s, a, b) in pairs do for heq in [false, true] do for cc in [false, true] do
    for (h, proof?) in [("no proof", none), ("congruent", some congrPlaceholderProof), ("congruent the other way", some eqCongrSymmPlaceholderProof)] do
      let set : GoalM Unit := do
        known its
        for e in [app2, app2', app2'', big] do internalize e 0
        if cc then for e in [a, b] do setENode e { (← getENode e) with funCC := true }
      let mk := if heq then mkHEqProofImpl else mkEqProofImpl
      say s!"{s} {heq} {cc}: {h}, forwards" (atGoal expr do set; joined a b proof?; mk a b)
      say s!"{s} {heq} {cc}: {h}, backwards" (atGoal expr do set; joined b a proof?; mk a b)
      say s!"{s} {heq} {cc}: {h}, by a third" (atGoal expr do set; joined a zero proof?; joined b zero proof?; mk a b)

/-! E-matching by a goal's own theorems -/
open EMatch in
run_meta do
  let thm (numParams : Nat) (patterns : List Expr) (proof := mkConst ``Nat.add_comm) : EMatchTheorem :=
    { levelParams := #[], proof, numParams, patterns, symbols := [], origin := .decl ``Nat.add_comm, kind := .eqLhs false, minIndexable := false, cnstrs := [] }
  let f1 (e : Expr) := mkApp (mkConst ``f) e
  let offset (p : Expr) (k : Nat) : Expr := mkApp2 (mkConst ``Grind.offset) p (nat k)
  let gen (h x : Expr) : Expr := mkApp4 (mkConst ``Grind.genPattern [1]) (mkConst ``Nat) h x (.bvar 0)
  let dontCare := mkConst (Name.mkSimple "[grind_dontcare]")
  let thms : List (String × EMatchTheorem) := [("no patterns", thm 2 []), ("one", thm 2 [f1 (.bvar 0)]), ("two", thm 2 [f1 (.bvar 0), f1 (.bvar 1)]),
    ("a variable past the last", thm 1 [f1 (.bvar 5)]), ("no parameters", thm 0 [f1 (.bvar 0)]), ("more parameters than the theorem has", thm 3 [f1 (.bvar 0)]),
    ("an offset of an offset", thm 1 [f1 (offset (offset (.bvar 0) 2) 3)]), ("an offset of anything", thm 1 [f1 (offset dontCare 2)]), ("an offset", thm 1 [f1 (offset (.bvar 0) 0)]),
    ("a generalized one", thm 3 [f1 (gen (.bvar 1) (.bvar 2))]), ("without its first", thm 3 [f1 (gen (nat 0) (.bvar 2))]), ("without its second", thm 3 [f1 (gen (.bvar 1) (nat 0))]), ("with one past the last", thm 1 [f1 (gen (.bvar 5) (.bvar 6))]), ("with its equation past the last", thm 1 [f1 (gen (.bvar 5) (.bvar 0))]),
    ("a variable alone", thm 2 [.bvar 0])]
  let its ← terms
  for (what, t) in thms do for new in [true, false] do
    let step : GoalM (Nat × Nat) := do
      known its
      modify fun s => if new then { s with ematch.newThms := s.ematch.newThms.push t } else { s with ematch.thms := s.ematch.thms.push t }
      let seen ← IO.mkRef (0, 0)
      let r ← Action.instantiate (← get) (fun g => do seen.set (g.ematch.numInstances, 1); return .closed []) (fun g => do seen.set (g.ematch.numInstances, 2); return .closed [])
      if r matches .stuck _ then seen.set (0, 3)
      seen.get
    say s!"{what} {new}: instantiate" (atGoal (fun (n, way) => return s!"{n} instances, {way}") step)
end
