import Lean
/-!
spec 027 FR27: what a run of `simp` leaves in its `Simp.State`, for a caller that gets the state back and for one that gets its
statistics alone; after an answer and after an exception that is caught; and that a second run with the same state finds it there.
-/
open Lean Meta Elab Term

opaque f : Nat → Nat
opaque g : Nat → Nat
axiom fg : ∀ n, f n = g n
axiom gz : ∀ n, 0 < n → g n = 0

/-- How many entries each cache of the state has, and the theorems used. -/
def counts (s : Simp.State) : String :=
  s!"cache {s.cache.toList.length}, dsimp {s.dsimpCache.size}, congr {s.congrCache.size}, used {s.usedTheorems.size}, steps {s.numSteps}"

def ofStats (s : Simp.Stats) : String := s!"used {s.usedTheorems.size}, tried {s.diag.triedThmCounter.toList.length}"

def term (s : String) : TermElabM Expr := do
  let e ← elabTerm (← ofExcept <| Parser.runParserCategory (← getEnv) `term s) none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def context (steps := 100000) : MetaM Simp.Context := do
  let thms ← [``fg, ``gz, ``List.length_append, ``Nat.add_comm, ``ite_self].foldlM (init := ({} : SimpTheorems)) fun s n => s.addConst n
  Simp.mkContext { maxSteps := steps } #[thms] (← getSimpCongrTheorems)

set_option diagnostics true in
set_option diagnostics.threshold 1000000 in
run_elab
  let terms ← ["∀ n : Nat, f (f n) = g n", "fun xs ys : List Nat => (xs ++ ys).length + f 3", "f (if 1 < 2 then f 0 else f 0)",
    "(fun x : Nat => f x) 2 = g 2", "∀ n, 0 < n → f n = 0", "(f 1, f 1, g 1)"].mapM term
  let ctx ← context
  let methods := Simp.mkDefaultMethodsCore #[(← Simp.getSimprocs)]
  -- (Each with nothing in `Meta`'s caches: what they have of the run before is another matter.)
  let run {α : Type} (k : MetaM α) : MetaM α := do modifyThe Meta.State ({ · with cache := {} }); k
  for e in terms do
    let before := (← getNGen).idx
    let (r, s) ← run <| Simp.mainCore e ctx {} methods
    let (r', s') ← run <| Simp.mainCore e ctx s methods
    let (r'', st) ← run <| Simp.main e ctx {} methods
    let (r3, st3) ← run do Meta.simp e ctx #[(← Simp.getSimprocs)]
    let (d, ds) ← run <| Simp.dsimpMainCore e ctx {} methods
    let (d', dst) ← run <| Simp.dsimpMain e ctx {} methods
    let (d3, dst3) ← run do Meta.dsimp e ctx #[(← Simp.getSimprocs)]
    logInfo m!"{r.expr}\n{counts s}\nagain: {counts s'}, {r'.expr == r.expr}\nmain: {ofStats st}, {r''.expr == r.expr}\n{""
      }simp: {ofStats st3}, {r3.expr == r.expr}\ndsimpMainCore: {counts ds}\ndsimpMain: {ofStats dst}, {d' == d}\n{""
      }dsimp: {ofStats dst3}, {d3 == d}, {(← getNGen).idx - before} names"

-- a run that throws, caught inside a `SimpM`: the state has what it found until then, and the next run in it goes on from there
run_elab
  let e ← term "∀ n : Nat, f (f n) = g n ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3"
  for steps in [1, 3, 5, 8, 13, 21] do
    let ctx ← context steps
    let methods := Simp.mkDefaultMethodsCore #[(← Simp.getSimprocs)]
    let ((first, second), s) ← Simp.SimpM.run ctx {} methods do
      let one : String ← try pure s!"{(← Simp.simp e).expr}" catch ex => pure s!"threw: {(← ex.toMessageData.toString)}"
      let there := counts (← get)
      let two : String ← try pure s!"{(← Simp.simp (mkNatLit 2)).expr}" catch ex => pure s!"threw: {(← ex.toMessageData.toString)}"
      return (s!"{one}; {there}", two)
    logInfo m!"{steps} steps: {first}\nthen {second}; {counts s}"
    let said : String ← try pure s!"{(← Simp.main e ctx {} methods).1.expr}" catch ex => ex.toMessageData.toString
    logInfo m!"main: {said}"

-- a method, a simproc or a discharger of the caller's keeps the state's reference, and somebody reads it after `main`
def keeping (saved : IO.Ref (Option (MetaM Simp.State))) : SimpM Unit :=
  controlAt MetaM fun run => do
    if (← saved.get).isNone then saved.set (some (run (get : SimpM Simp.State)))
    run (pure ())

run_elab
  let e ← term "fun a : Nat => (a + 0) + (a + 0) = f (a + 0) ∧ (0 < 1 → f 1 = 0)"
  for steps in [100000, 7] do
    let ctx ← Simp.mkContext { maxSteps := steps } #[← getSimpTheorems, ← [``fg, ``gz].foldlM (init := ({} : SimpTheorems)) fun s n => s.addConst n]
      (← getSimpCongrTheorems)
    for k in [(0 : Nat), 1, 2, 3] do
      let saved ← IO.mkRef none
      let defaults := Simp.mkDefaultMethodsCore #[(← Simp.getSimprocs)]
      let methods : Simp.Methods := match k with
        | 0 => { defaults with pre := fun e => do keeping saved; defaults.pre e }
        | 1 => { defaults with post := fun e => do keeping saved; defaults.post e }
        | 2 => { defaults with dpre := fun _ => do keeping saved; return .continue }
        | _ => { defaults with discharge? := fun e => do keeping saved; defaults.discharge? e }
      let said : String ← try pure s!"{(← Simp.main e ctx {} methods).1.expr}" catch ex => ex.toMessageData.toString
      let after ← match ← saved.get with | some s => counts <$> s | none => pure "never asked"
      let saved' ← IO.mkRef none
      let dsaid : String ← try pure s!"{(← Simp.dsimpMain e ctx {} (match k with
        | 2 => { defaults with dpre := fun _ => do keeping saved'; return .continue }
        | _ => { defaults with dpost := fun _ => do keeping saved'; return .continue })).1}" catch ex => ex.toMessageData.toString
      let dafter ← match ← saved'.get with | some s => counts <$> s | none => pure "never asked"
      logInfo m!"{steps} steps, {k}: {said}; {after}\ndsimp: {dsaid}; {dafter}"
