import Lean
/-!
spec 027 FR82: a program makes a state of `grind`'s ring solver by hand, and the solver goes on from it as Lean's does: derivations of each kind, among them one that
says it was normalized by a constant where the equation that it names is none (Lean reports a panic there, and goes on), equations with each kind of proof, a queue
whose equations have numbers past 2^64, a basis in no order, one that has each equation twice, and a count of steps past the limit.
-/
open Lean Meta Grind Arith CommRing Sym.Arith Lean.Grind.CommRing

abbrev theGoal := ∀ (α : Type) [Lean.Grind.CommRing α] (x y : α), x * y = 1 → x = y → x + y ≠ 2 * y → False

/-- `f` in the ring of the goal's variables `x` and `y`, before the solver has seen any fact; then what `check` says. -/
def inRing (what : String) (f : Array Lean.Expr → RingM Unit) : MetaM Unit := do
  let goal ← mkFreshExprMVar (← getConstInfoDefn ``theGoal).value
  let (_, goal) ← goal.mvarId!.intros
  goal.withContext do
    try
      discard <| GrindM.runAtGoal goal (← mkDefaultParams { ring := false }) fun goal => GoalM.run' goal do
        withTheReader Grind.Context (fun ctx => { ctx with config.ring := true }) do
          for e in (← get).exprs do CommRing.internalize e none
          let vars := (← CommRing.get').rings[0]!.vars
          RingM.run 0 (f vars.toArray)
          let r ← CommRing.check'
          IO.println s!"{what}: check {r}, inconsistent {← isInconsistent}"
    catch e => IO.println s!"{what}: error {← e.toMessageData.toString}"

def x : RingExpr := .var 0
def y : RingExpr := .var 1
def px : Poly := .add 1 (.mult ⟨0, 1⟩ .unit) (.num 0)
def pxy : Poly := (x.sub y).toPoly
def eqn (p : Poly) (a b : Lean.Expr) (id := 100) : EqCnstr := { p, h := .core a b x y, sugar := p.degree, id }

/-- The solver is to look at its state once more. -/
def again : RingM Unit := modifyCommRingState fun s => { s with recheck := true }

/-- The goal's disequality, said to come of `d`. -/
def diseq (d : PolyDerivation) (ofSemiring? : Option (SemiringExpr × SemiringExpr) := none) : RingM Unit := do
  for fact in (← getThe Goal).facts do
    let_expr Not p := fact | continue
    let some (_, lhs, rhs) := p.eq? | continue
    saveDiseq { lhs, rhs, rlhs := x.add y, rrhs := (Expr.num 2).mul y, d, ofSemiring? }
  again

run_meta inRing "a disequality of a constant that's none, 0 left" fun v => diseq (.normEq0 (.num 0) (.input pxy) (eqn px v[0]! v[1]!))
run_meta inRing "a disequality of a constant that's none, not 0 left" fun v => diseq (.normEq0 pxy (.input pxy) (eqn px v[0]! v[1]!))
run_meta inRing "a disequality of 0" fun _ => diseq (.input (.num 0))
run_meta inRing "a disequality of 5" fun _ => diseq (.input (.num 5))
run_meta inRing "a disequality of a step by 0" fun v => diseq (.step (.num 0) 0 (.input px) 5 .unit (eqn px v[0]! v[1]!))
run_meta inRing "a disequality of a step by 1" fun v => diseq (.step (.num 0) 1 (.input px) (-1) .unit (eqn px v[0]! v[1]!))
run_meta inRing "a disequality of a step by 3" fun v => diseq (.step (.num 0) 3 (.input px) (-3) .unit (eqn px v[0]! v[1]!))
run_meta inRing "a disequality of two steps and a number" fun v => do
  let c := eqn px v[0]! v[1]!
  diseq (.normEq0 (.num 0) (.step (.num 6) 1 (.step px 1 (.input pxy) 2 (.mult ⟨1, 3⟩ .unit) c) 5 .unit c) (eqn (.num 6) v[0]! v[1]!))
run_meta inRing "a disequality of a semiring" fun _ => diseq (.input (.num 0)) (some (x, y))
run_meta inRing "two disequalities, of which the first one closes" fun _ => do diseq (.input (.num 0)); diseq (.input pxy)
run_meta inRing "equations with each kind of proof" fun v => do
  let c := eqn px v[0]! v[1]!
  let c5 := eqn (.num 5) v[0]! v[1]! 101
  let made (p : Poly) (h : EqCnstrProof) (id : Nat) : EqCnstr := { p, h, sugar := 1, id }
  addNewEq (made pxy (.superpose 1 .unit c 2 (.mult ⟨1, 1⟩ .unit) c) 102)
  addNewEq (made (pxy.addConst 7) (.simp 1 c 2 (.mult ⟨1, 1⟩ .unit) c) 103)
  addNewEq (made (.num 12) (.gcd 1 2 c5 c5) 104)
  addNewEq (made (.num 18) (.numEq0 3 c5 c5) 105)
  addNewEq (made (.num 0) (.mul 3 c) 106)
  diseq (.input ((x.sub y).toPoly))
run_meta inRing "a queue with large numbers" fun v => do
  let c (p : Poly) (sugar id : Nat) : EqCnstr := { p, h := .core v[0]! v[1]! x y, sugar, id }
  let xy : Poly := ((x.mul y).sub (.num 1)).toPoly
  let xx : Poly := ((x.pow 2).sub y).toPoly
  modifyCommRingState fun s => { s with queue := [c xy 2 7, c xx 2 7, c xx 1 9, c xy 1 9, c px 5 1, c xx 0 (2^70), c xy 0 (2^64)].foldl (·.insert ·) s.queue }
  let q := (← getCommRingState).queue.toList.map fun c => (c.p.degree, c.sugar, c.id)
  IO.println s!"{q}"
  if let some n ← getNext? then IO.println s!"next {n.sugar} {n.id}, left {(← getCommRingState).queue.toList.length}"
run_meta inRing "a basis in no order" fun v => do
  let c (p : Poly) (id : Nat) : EqCnstr := { p, h := .core v[0]! v[1]! x y, sugar := 2, id }
  modifyCommRingState fun s => { s with basis := [c px 1, c ((x.pow 2).sub y).toPoly 2, c ((x.mul y).sub (.num 1)).toPoly 3], recheck := true }
  addNewEq (c ((y.pow 3).add x).toPoly 200)
  IO.println s!"{(← getCommRingState).basis.map (·.id)}"
run_meta inRing "the next number is 2^64 - 1" fun v => do
  modifyCommRingState fun s => { s with nextId := 2^64 - 1 }
  processNewEq v[0]! v[1]!
  IO.println s!"{(← getCommRingState).nextId}"
run_meta inRing "steps past the limit" fun _ => do
  modify' fun s => { s with steps := 2^70 }
  IO.println s!"{← checkMaxSteps}"
run_meta inRing "a basis that has each equation twice" fun v => do
  processNewEq v[0]! v[1]!
  let b := (← getCommRingState).basis
  modifyCommRingState fun s => { s with basis := b ++ b }
  again
  let r ← CommRing.check
  IO.println s!"{r matches .closed} {(← getCommRingState).basis.length} {(← getCommRingState).queue.toList.length}"
