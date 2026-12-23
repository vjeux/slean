import Lean

open Lean Meta Grind

/-- Every field of the goal that is `grind`'s graph, by its terms' numbers. -/
def graph (g : Goal) : String :=
  let idx (e : Expr) := (g.getENode? e).map (·.idx)
  let node (n : ENode) := (n.idx, idx n.next, idx n.root, idx n.congr, n.target?.map idx, n.size, n.generation, n.mt,
    [n.flipped, n.interpreted, n.ctor, n.hasLambdas, n.heqProofs, n.funCC, n.proof?.isSome])
  let sorted (l : List Nat) := l.toArray.qsort (· < ·)
  let nums (l : List (Option Nat)) := sorted (l.map (·.getD 1000000))
  let nodes := g.exprs.toList.map fun e => (g.getENode? e).map node
  let parents := g.exprs.toList.map fun e => (g.parents.find? { expr := e }).map (·.elems.map idx)
  let apps := sorted (g.appMap.toList.map fun (_, l) => l.length)
  s!"{reprStr nodes} {reprStr parents} {nums (g.congrTable.toList.map (idx ·.e))} {apps} \
    {g.indicesFound.toList.length} {g.nextIdx} {g.facts.size} {g.ematch.preInstances.toList.length} {g.inconsistent}"

/-- What the callbacks saw. -/
initialize seen : IO.Ref UInt64 ← IO.mkRef 7

def see (what : String) : GoalM Unit := do
  let s := hash s!"{what} {graph (← get)}"
  seen.modify (mixHash · s)

initialize solver : SolverExtension Unit ← registerSolverExtension (pure ())

initialize
  solver.setMethods
    (internalize := fun e _ => do
      see s!"internalize {(← get).enodeMap.contains { expr := e }}"
      if e.isAppOf ``HAdd.hAdd then solver.markTerm e)
    (newEq := fun a b => do see s!"newEq {(← get).hasSameRoot a b}")
    (newDiseq := fun _ _ => see "newDiseq")
    (mbtc := do see "mbtc"; return false)
    (action := fun goal kna _ => do
      let (_, goal) ← GoalM.run goal (see "action")
      kna goal)
    (check := do see "check"; return false)
