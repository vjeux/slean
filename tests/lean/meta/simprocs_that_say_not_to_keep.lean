import Lean
/-! A simproc may say of its answer that it isn't to be kept (`cache := false`). `SimprocEntry.try` gives each answer back by `Result.addExtraArgs`,
which makes a new one that is to be kept, also where there is no argument to add. So official Lean asks a simproc once for each term,
whatever it says, and what a simproc does besides its answer (here a count and a message) is seen as often. -/
open Lean Meta Simp

opaque f : Nat → Nat
opaque g : Nat → Nat
opaque h : Nat → Nat
opaque F : Nat → Nat → Nat
opaque G : Nat → Nat → Nat
opaque p : Nat → Nat → Nat → Prop
axiom fg : f = g
axiom gh : g = h
axiom FG : F = G

/-! ## By the simprocs' own functions -/

/-- `a x` becomes `b x`, by `eq : a = b`; how often it was asked is counted in `asked`. -/
def rewrites (asked : IO.Ref Nat) (a b eq : Name) (step : Result → Step) (cache : Bool) : Simproc := fun e => do
  unless e.isAppOfArity a 1 do return .continue
  asked.modify (· + 1)
  return step { expr := mkApp (mkConst b) e.appArg!, proof? := some (← mkCongrFun (mkConst eq) e.appArg!), cache }

/-- A set of these simprocs, each for every term. -/
def setOf (post : Bool) (procs : List Simproc) : Simprocs :=
  procs.zipIdx.foldl (init := {}) fun s (proc, i) => s.addCore #[.star] ((`t).appendIndexAfter i) post (.inl proc)

def ask (what : String) (post : Bool) (steps : List (List (Name × Name × Name × (Result → Step) × Bool))) : MetaM Unit := do
  let asked ← IO.mkRef 0
  let sets := steps.map fun s => setOf post (s.map fun (a, b, eq, step, cache) => rewrites asked a b eq step cache)
  let t := mkApp (mkConst ``f) (mkNatLit 1)
  let e := mkApp3 (mkConst ``p) t t t
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Meta.simp e ctx (simprocs := sets.toArray)
  if let some pr := r.proof? then check pr
  logInfo m!"{what}{if post then ", post" else ", pre"}: {r.expr}, asked {← asked.get} times"

#eval show MetaM Unit from do
  let next (r : Result) : Step := .continue (some r)
  for post in [true, false] do
    for c1 in [true, false] do
      for c2 in [true, false] do
        for (n, last) in [("visit", Step.visit), ("done", Step.done), ("continue", next)] do
          let s1 := (``f, ``g, ``fg, next, c1)
          let s2 := (``g, ``h, ``gh, last, c2)
          ask s!"two sets, kept {c1} and {c2}, {n}" post [[s1], [s2]]
          ask s!"one set, kept {c1} and {c2}, {n}" post [[s1, s2]]
          ask s!"one set, then one with nothing, kept {c1} and {c2}, {n}" post [[s1, s2], []]
          ask s!"three sets, kept {c1} and {c2}, {n}" post [[s1], [], [s2]]

/-! ## In a file -/

/-- `f x` is `g x`, and that isn't to be kept. -/
simproc f_is_g (f _) := fun e => do
  logInfo m!"asked for {e}"
  return .continue (some { expr := mkApp (mkConst ``g) e.appArg!, proof? := some (← mkCongrFun (mkConst ``fg) e.appArg!), cache := false })

example (hp : p (g 1) (g 1) (g 2)) : p (f 1) (f 1) (f 2) := by
  simp
  exact hp

/-- With an argument more than the pattern has: `F` alone is `G`. -/
simproc F_is_G (F) := fun e => do
  logInfo m!"asked for {e}"
  return .done { expr := mkConst ``G, proof? := some (mkConst ``FG), cache := false }

example (hp : p (G 1 2) (G 1 2) (G 1 3)) : p (F 1 2) (F 1 2) (F 1 3) := by
  simp
  exact hp

/-- One that gives the term back and has something to say about it: also asked once. -/
simproc looks (g _) := fun e => do
  logInfo m!"looks at {e}"
  return .continue (some { expr := e, cache := false })

example (hp : p (g 1) (g 1) (g 1)) : p (f 1) (g 1) (f 1) := by
  simp
  exact hp

/-! ## The calculation of `simp +arith`, which isn't a simproc, does say it: what is no whole sum yet is asked again. -/

example (x y : Nat) (h : x + x + y = 7) : 2 * x + y = 7 := by
  simp +arith at h ⊢
  exact h
