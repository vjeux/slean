import Lean
/-!
spec 001 FR5: what each step of `cutsat`'s search takes in heartbeats, beside stock Lean's counts (4.37.0's), which are in the file: none more than 5 above
them, or one in a hundred where that's more, and all together between eight tenths of them and all of them, give or take one a step and one in a
hundred: stock Lean's own change by a few with the file's text and with where its terms lie (a step that puts the variables into another order makes
a table of them by address), and its run says whether the counts here are still its own. The same search runs from the same state with one step more each time, through `check`,
first over the rational numbers and then over the integers; what that takes more is the last step's, with the conflicts after it. (Which step makes a table
larger changes from run to run, so a step may count a few more than in the file.) While one number stood for every step, some counted half as much again as
stock Lean's and others two thirds, and a search could end just below the limit where stock Lean stops: its proof then took four minutes and 16 GB.
-/
open Lean Meta Grind Arith Cutsat
set_option linter.unusedVariables false

/-- `p`'s facts are told to the solver; then what each of the first steps takes, beside `leans`. -/
def steps (p : Name) (leans : Array Nat) : MetaM Unit := do
  let goal ← mkFreshExprMVar (← getConstInfoDefn p).value
  let (_, goal) ← goal.mvarId!.intros
  goal.withContext do
  discard <| GrindM.runAtGoal goal (← mkDefaultParams { lia := false }) fun goal => GoalM.run' goal do
  withTheReader Grind.Context (fun ctx => { ctx with config.lia := true }) do
    for fact in (← get).facts do
      let (is, e) := match fact.not? with
        | some e => (false, e)
        | none => (true, fact)
      match_expr e with
      | Eq _ l r =>
        Cutsat.internalize l none
        Cutsat.internalize r none
        if is then processNewEq l r else processNewDiseq l r
      | LE.le _ _ _ _ => propagateLe e is
      | Dvd.dvd _ _ _ _ => propagateIntDvd e
      | _ => continue
    let before ← getThe Goal
    let run (qlia : Bool) (n : Nat) : GoalM Nat := do
      set before
      let a ← IO.getNumHeartbeats
      withTheReader Grind.Context (fun ctx => { ctx with config.liaSteps := n, config.qlia := qlia }) do discard check
      return (← IO.getNumHeartbeats) - a
    let mut all := #[]
    -- (how many steps the first search takes, if it comes to its end)
    discard <| run true 24
    let first := (← get').steps
    for (qlia, first) in [(true, 0), (false, first)] do
      -- (once before for what's made once, and the search without a step isn't one of its steps)
      discard <| run qlia (first + 1)
      let mut last ← run qlia (first + 1)
      for n in [2:24] do
        let took ← run qlia (first + n)
        if (← isInconsistent) || (← get').assignment.size == (← get').vars.size then break
        all := all.push (took - last)
        last := took
    let above := (all.zip leans).toList.zipIdx.filter fun ((a, b), _) => a > b + max 5 (b / 100)
    let near := all.sum ≤ leans.sum + all.size + leans.sum / 100 && 10 * all.sum ≥ 8 * leans.sum
    println! "{p}: {all.size} steps of {leans.size}, above stock Lean's: {above}; all together near them: {near}"

abbrev goal1 := ∀ x0 x1 x2 x3 x4 x5 x6 : Int, 67 ∣ 34*x5 + 114*x6 → 18*x4 + 31*x5 ≤ 71 → 71*x0 - 25*x2 + 94*x5 + 53*x6 ≤ 22 →
  -118*x0 + 11*x1 + 101*x4 - 27*x6 ≤ 313 → 25*x1 + 97*x2 - 118*x3 - 115*x6 ≤ 90 → -40*x1 + 15*x6 ≤ -137 → -23 ≤ 18*x4 + 31*x5 →
  28 ≤ 25*x1 + 97*x2 - 118*x3 - 115*x6 → 76*x1 - 107*x6 ≤ 289 → -78 ≤ 71*x0 - 25*x2 + 94*x5 + 53*x6 → 29*x0 + 24*x5 ≠ -54 →
  196 ≤ -118*x0 + 11*x1 + 101*x4 - 27*x6 → False
run_meta steps ``goal1 #[42, 116, 35, 168, 260, 278, 97, 248, 223, 140, 14, 35, 35, 77, 35, 314, 446, 40, 35, 35, 87, 81, 2112, 35, 42, 41, 35,
  151, 221, 547, 42, 41, 35]

abbrev goal2 := ∀ x0 x1 x2 x3 : Int, -39*x0 + 59*x1 - 73*x3 ≤ 223 → -130 ≤ -x0 + 4*x2 - 65*x3 → 22*x0 - 64*x1 + 26*x2 ≤ -123 →
  109*x0 + 72*x1 + 105*x3 ≤ 132 → 62 ∣ -105*x0 - 118*x2 → -x1 + 110*x2 + 87*x3 ≤ -227 → 223 ≤ -39*x0 + 59*x1 - 73*x3 → 88*x1 + 27*x2 + 19*x3 ≤ -99 →
  -174 ≤ -97*x0 - 10*x1 - 113*x2 + 28*x3 → 46*x0 + 112*x2 ≠ 18 → -196 ≤ 22*x0 - 64*x1 + 26*x2 → -97*x0 - 10*x1 - 113*x2 + 28*x3 ≤ -102 →
  -33*x0 + 62*x1 - 29*x2 - 32*x3 ≤ -113 → -172 ≤ -33*x0 + 62*x1 - 29*x2 - 32*x3 → -x0 + 4*x2 - 65*x3 ≤ -41 → False
run_meta steps ``goal2 #[35, 14, 35, 14, 14, 636, 67, 14, 14, 634, 142, 57, 14, 102, 14, 14, 631, 176, 79, 14, 182, 14]

abbrev goal3 := ∀ x0 x1 x2 x3 x4 x5 x6 : Int, x2 ≤ 9 → -3*x4 - x6 - 3*x3 ≤ -4 → x6 + 2*x5 ≤ 9 → -2*x5 - 3*x6 + 3*x4 ≤ -3 → -3*x4 + 2*x3 ≤ -2 →
  -x0 - 3*x6 ≤ -2 → 3*x0 - x1 + x6 ≤ 6 → 4 ∣ 2*x3 + x0 - x2 + 4 → ¬ 2*x0 + x6 ≤ -3 → False
run_meta steps ``goal3 #[35, 35, 160, 67, 136, 110, 126, 35, 67, 35, 244, 74]

abbrev goal4 := ∀ x0 x1 x2 x3 x4 : Int, 116*x3 ≤ -48 → -57*x1 + 72*x0 + 117*x2 ≠ -147 → -104*x2 ≤ 158 → -8*x1 + 67*x4 + 89*x2 - 27*x0 = -298 →
  64*x2 + 79*x4 ≠ -166 → 49 ∣ -69*x1 + 21*x2 - 47*x4 + 90 → 23*x3 + 29*x0 = -38 → -26*x3 - 74*x1 + 109*x2 ≤ -148 → ¬ -21*x4 + 57*x3 ≤ -40 → False
run_meta steps ``goal4 #[14, 14, 14, 14, 14, 35, 14, 14, 14, 14, 14, 14, 35, 58, 42, 305, 57, 14, 14, 14, 14, 14, 92, 377, 130, 283, 36, 195, 57,
  246, 96, 165, 440, 218, 339, 285, 124, 249, 963, 9, 317, 152, 2155, 57]

abbrev goal5 := ∀ x0 x1 x2 x3 x4 : Int, -164 ≤ 93*x2 + 96*x4 → 93*x2 + 96*x4 ≤ -142 → 119 ≤ -39*x0 - 54*x1 + 70*x3 → -10*x2 ≤ 282 →
  24*x2 - 28*x4 ≤ 128 → -39*x0 - 54*x1 + 70*x3 ≤ 132 → False
run_meta steps ``goal5 #[168, 35, 35, 35, 953, 35, 35, 954, 35, 35, 956, 35, 35, 956, 35, 35, 956, 35, 35, 956, 35, 35, 956, 35, 35]

abbrev goal6 := ∀ x0 x1 x2 x3 x4 x5 x6 : Int, 38 ≤ -16*x0 - x1 - 2*x5 → 11*x2 - 7*x5 - 9*x6 ≤ 51 → -9*x1 + 2*x2 + 8*x4 ≤ 40 → 17*x0 + 6*x5 ≤ 10 →
  -2*x2 + 20*x5 ≠ 2 → -16*x0 - 3*x1 + 19*x5 + 16*x6 ≤ 8 → -16*x0 - x1 - 2*x5 ≤ 47 → 1 ≤ -16*x0 - 3*x1 + 19*x5 + 16*x6 → -x0 - 6*x3 ≤ -3 →
  -2 ≤ 17*x0 + 6*x5 → -14*x2 + 5*x5 ≤ 6 → 28 ≤ -9*x1 + 2*x2 + 8*x4 → 14*x2 - 18*x3 + 17*x4 ≤ -10 → False
run_meta steps ``goal6 #[35, 233, 67, 209, 164, 163, 223, 270, 137, 57, 100, 253, 204, 144, 120, 14, 14, 2091, 35, 157, 57, 122, 226, 310, 393,
  212, 79, 282, 120, 2226, 57, 156, 79, 121, 225, 310, 348, 189, 101]
