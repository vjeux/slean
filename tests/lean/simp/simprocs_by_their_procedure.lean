import Lean
/-! spec 002 FR38, spec 023 FR108: a simproc is its procedure, not the name it is under: `Simprocs.addCore` puts any
procedure under any name, one of Lean's built-in ones, or one name twice. -/
open Lean Meta Simp

def say (who : String) : Simproc := fun e => do
  logInfo m!"{who}: {e}"
  return .continue

def sayD (who : String) : DSimproc := fun e => do
  logInfo m!"{who}, a dsimproc: {e}"
  return .continue

/-- Simp's result on `e` with the sets of procedures `sets`, each under its name. -/
def simpWith (e : Expr) (sets : List (List (Name × Bool × (Simproc ⊕ DSimproc)))) : MetaM Unit := do
  let keys := (← getSimprocDeclKeys? ``Nat.reduceMul).get!
  let sets := sets.map fun s =>
    s.foldl (fun (ss : Simprocs) (n, post, p) => ss.addCore keys n post p) ({} : Simprocs)
  let (r, _) ← simp e (← mkContext) sets.toArray
  logInfo m!"{e} ==> {r.expr}"

run_meta
  let e ← mkMul (mkNatLit 2) (mkNatLit 3)
  let own : Name := ``Nat.reduceMul
  -- The file's procedure under the name of Lean's.
  simpWith e [[(own, true, .inl (say "mine"))]]
  simpWith e [[(own, true, .inr (sayD "mine"))]]
  simpWith e [[(own, false, .inl (say "before"))]]
  -- Lean's own, under its name, under another and under one the engine has something else for.
  simpWith e [[(own, true, .inr Nat.reduceMul)]]
  simpWith e [[(`other, true, .inr Nat.reduceMul)]]
  simpWith e [[(``Nat.reduceAdd, true, .inr Nat.reduceMul)]]
  -- One name, two procedures: before and after, and in two sets.
  simpWith e [[(own, false, .inl (say "before")), (own, true, .inl (say "after"))]]
  simpWith e [[(own, true, .inl (say "first"))], [(own, true, .inl (say "second"))]]
  simpWith e [[(`same, true, .inl (say "first"))], [(`same, true, .inr Nat.reduceMul)]]
  let (r, _) ← dsimp e (← mkContext)
    #[({} : Simprocs).addCore (← getSimprocDeclKeys? own).get! own true (.inr (sayD "in dsimp"))]
  logInfo m!"{r}"
