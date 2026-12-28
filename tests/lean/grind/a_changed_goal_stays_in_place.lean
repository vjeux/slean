import Lean
/-!
spec 027 FR81: a program changes a field of `cutsat`'s, `linarith`'s or `order`'s, again and again. The goal is still the one that it was, and not a copy of it: its
map of terms stands at the same address after each change, however many there are. (With a copy for each, a search of 420,000 rounds by `cutsat`'s
`resolveConflict`, called by a program, took 131 s, where stock Lean takes 5: a copy has a word for every 32 constraints that the solver has made.)
-/
open Lean Meta Grind Arith

/-- Where the goal's map of terms is. -/
unsafe def placeImpl : GoalM USize := return ptrAddrUnsafe (← getThe Goal).enodeMap
@[implemented_by placeImpl] opaque place : GoalM USize

/-- After how many of `n` changes the map is in another place, once a solver was asked. -/
def moved (n : Nat) (change : GoalM Unit) (ask : GoalM Bool) : GoalM Nat := do
  let mut last ← place
  let mut moved := 0
  for _ in [0:n] do
    change
    discard ask
    let now ← place
    if now != last then moved := moved + 1
    last := now
  return moved

abbrev wholeNumbers := ∀ x y : Int, x + 2 * y ≤ 3 → 2 * x ≤ y → False
abbrev aField := ∀ (α : Type) [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] (x y : α), x + 2 * y ≤ 3 → 2 * x ≤ y → False

def ask (p : Name) (what : String) (change : GoalM Unit) (asked : GoalM Bool) : MetaM Unit := do
  let goal ← mkFreshExprMVar (← getConstInfoDefn p).value
  let (_, goal) ← goal.mvarId!.intros
  goal.withContext do
    discard <| GrindM.runAtGoal goal (← mkDefaultParams {}) fun goal => GoalM.run' goal do
    for n in [10, 100, 1000] do
      IO.println s!"{what}: {← moved n change asked} of {n} changes moved the goal's map"

run_meta do
  ask ``wholeNumbers "cutsat" (Cutsat.modify' fun s => { s with diseqs := s.diseqs.set 0 {} }) Cutsat.inconsistent
run_meta do
  let change := Linear.modify' fun s => { s with structs := s.structs.modify 0 fun t => { t with diseqs := t.diseqs.set 0 {} } }
  ask ``aField "linarith" change (Linear.LinearM.run 0 Linear.inconsistent)
run_meta do
  let change := Order.modify' fun s => { s with structs := s.structs.modify 0 fun t => { t with cnstrsOf := {} } }
  ask ``wholeNumbers "order" change (do return (← Order.get').structs.size == 0)
