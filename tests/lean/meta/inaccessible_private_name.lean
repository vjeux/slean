import Lean
open Lean Meta

/-!
spec 004 FR3: `isInaccessiblePrivateName` and `instMonadResolveNameOfMonadLift`
(Lean/ResolveName.lean, as the compiled code builds them) are ported. This prints slean's
results, compared with Lean's.
-/

private def secret := 1

#eval show MetaM Unit from do
  IO.println (← isInaccessiblePrivateName ``Nat.add)
  IO.println (← isInaccessiblePrivateName (mkPrivateName (← getEnv) `secret))
  let env ← getEnv
  let imported := env.constants.map₁.fold (init := none) fun acc n _ =>
    if acc.isNone && isPrivateName n then some n else acc
  match imported with
  | some n => IO.println (← isInaccessiblePrivateName n)
  | none => IO.println "no imported private name"
  -- under `withExporting`, every private name is inaccessible
  withExporting do
    IO.println (← isInaccessiblePrivateName (mkPrivateName (← getEnv) `secret))

-- the lifted instance, at `TermElabM` (lifted from `CoreM`'s)
#eval show Elab.TermElabM Unit from do
  IO.println (← getCurrNamespace)
  IO.println ((← getOpenDecls).length)
