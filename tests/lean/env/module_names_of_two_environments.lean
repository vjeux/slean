import Lean

/-!
spec 036 FR4: up to Lean 4.35 `EnvironmentHeader.moduleNames` makes the list of an environment's modules at each call, and a
package's own code may ask for it once for each constant. slean gives it the list that it made for that environment. Four
environments, two of them of the same modules, asked by turns and by eight tasks at once, each have their own; and what a
caller makes of a list is the caller's.
-/

open Lean

def ownNames (env : Environment) : Array Name :=
  env.header.modules.map (·.module)

/-- How many of `n` answers, asked of the three by turns, aren't what the environment's own modules say. -/
def wrongAnswers (envs : Array (Environment × Array Name)) (first n : Nat) : Nat := Id.run do
  let mut wrong := 0
  for i in [first : first + n] do
    -- (now the same one again, now another)
    let some (env, own) := envs[(i / (1 + i % 3)) % envs.size]? | return n
    if env.header.moduleNames != own then
      wrong := wrong + 1
    let changed := env.header.moduleNames.push `Another |>.set! 0 `First
    if changed.size != own.size + 1 || env.header.moduleNames != own then
      wrong := wrong + 1
  return wrong

#eval show CoreM Unit from do
  let import' (m : Name) := importModules #[{ module := m }] {}
  let envs := #[← import' `Init.Prelude, ← import' `Init.Data.List.Basic, ← import' `Init.Prelude, ← getEnv]
  let envs := envs.map fun env => (env, ownNames env)
  IO.println s!"{envs.map fun (env, _) => env.header.moduleNames.take 5}"
  IO.println s!"{envs.map fun (env, own) => env.header.moduleNames.size == own.size}"
  let tasks ← (List.range 8).mapM fun i => IO.asTask (prio := .dedicated) (pure (wrongAnswers envs (7 * i) 300))
  IO.println s!"{← tasks.mapM fun t => IO.ofExcept t.get}"
  IO.println s!"{wrongAnswers envs 0 300}"
