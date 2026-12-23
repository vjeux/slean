import Lean
open Lean Meta Elab Tactic

/-!
spec 003 FR27: a `grind` goal that a program passes around and gives back to `grind`: shared
(`ShareCommon`), read on other threads, kept in references and promises, marked persistent, written to a file
and read again. The output is reference Lean's.
-/

def seen (g : Grind.Goal) : List Nat :=
  [g.nextIdx, g.exprs.size, g.enodeMap.toList.length, g.parents.toList.length, g.congrTable.toList.length,
    g.appMap.toList.length, g.indicesFound.toList.length, g.ematch.preInstances.toList.length]

def succ (n : Nat) : Expr := mkApp (mkConst ``Nat.succ) (mkNatLit n)

/-- What `grind` makes of `goal` with one more term. -/
def goesOn (what : String) (goal : Grind.Goal) (n : Nat) : Grind.GrindM Unit := do
  let (k, goal') ← Grind.GoalM.run goal do
    Grind.internalize (← Sym.shareCommon (succ n)) 0
    return (← Grind.getExprs).size
  logInfo m!"{what}: {seen goal} {k} {seen goal'}"

unsafe def onDiskImpl (goal : Grind.Goal) (k : Grind.Goal → Grind.GrindM Unit) : Grind.GrindM Unit := do
  IO.FS.withTempFile fun _ path => do
    saveModuleData path `goal (unsafeCast goal)
    let (x, region) ← readModuleData path
    k (unsafeCast x)
    let _ := region


@[implemented_by onDiskImpl]
opaque onDisk (goal : Grind.Goal) (k : Grind.Goal → Grind.GrindM Unit) : Grind.GrindM Unit

unsafe def keepImpl (goal : Grind.Goal) : BaseIO Grind.Goal := Runtime.markPersistent goal

@[implemented_by keepImpl]
opaque keep (goal : Grind.Goal) : BaseIO Grind.Goal

example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c := by
  run_tac withoutModifyingMCtx do
    let mvarId ← getMainGoal
    let params ← Grind.mkDefaultParams {}
    Grind.GrindM.runAtGoal mvarId params fun goal => do
      goesOn "as it is" goal 10
      let shared := ShareCommon.shareCommon' goal
      goesOn "shared" shared 11
      goesOn "and the first" goal 12
      -- on another thread
      let t := Task.spawn fun _ => (seen goal, (goal.getENode? goal.exprs[1]!).map (·.idx))
      logInfo m!"{t.get}"
      goesOn "after the other thread" goal 13
      let p ← IO.Promise.new (α := Grind.Goal)
      p.resolve goal
      goesOn "from a promise" p.result!.get 14
      let r ← IO.mkRef goal
      goesOn "from a reference" (← r.get) 15
      let t ← IO.asTask do
        let g ← r.get
        r.set { g with nextIdx := 50 }
        return seen g
      logInfo m!"{← IO.ofExcept t.get}"
      goesOn "changed on another thread" (← r.get) 16
      goesOn "kept for good" (← keep goal) 17
      goesOn "and once more" goal 18
      onDisk goal fun g => do
        goesOn "from a file" g 19
        goesOn "from a file again" g 20
      goesOn "the last" goal 21
  grind
