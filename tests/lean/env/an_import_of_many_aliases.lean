import Lean
/-!
spec 002 FR34. An import puts every alias that its modules declare (`export`) into one table. Each goes into the table that's there, as in
Lean: one that's copied for each of them takes the square of what's imported. (A build of 69,000 modules ends in files that each import
36,000 of them, with 70,000 aliases, and each of these files took 73 seconds for this table.)
-/
open Lean

/-- `n` modules' aliases, eight each; every fourth name has two, one of which comes a second time. -/
def modules (n : Nat) : Array (Array AliasEntry) :=
  (Array.range n).map fun i => (Array.range 8).map fun j =>
    let k := 8 * i + j
    (.num `a (k / 4 * 4 + min (k % 4) 1), .num `b (k / 4 * 4 + min (k % 4) 2))

def imported (env : Environment) (es : Array (Array AliasEntry)) : IO AliasState := do
  let (_, s) ← (aliasExtension.addImportedFn es).run { env, opts := {} }
  return s

run_meta do
  let env ← getEnv
  let es := modules 3
  let s ← imported env es
  for (a, _) in es.flatten do logInfo m!"{a}: {s.find? a}"
  logInfo m!"{(s.fold (init := #[]) fun out a bs => out.push (a, bs)).qsort (fun x y => Name.quickLt x.1 y.1)}"

def took (env : Environment) (n : Nat) : IO Nat := do
  let es := modules n
  if es.any (·.size != 8) then throw <| .userError "a module without aliases"
  let start ← IO.monoMsNow
  let s ← imported env es
  let ms := (← IO.monoMsNow) - start
  if (s.find? (.num `a 0)).isNone then throw <| .userError "no aliases"
  return ms

run_meta do
  let env ← getEnv
  _ ← took env 200
  let few := min (← took env 1000) (← took env 1000)
  let more := min (← took env 8000) (← took env 8000)
  -- (eight times the aliases: eight times the time; the square would be 64. The 2 s are for a busy machine.)
  logInfo (if more ≤ 20 * few + 2000 then "it grows with what's imported" else m!"{few} ms, then {more} ms")
