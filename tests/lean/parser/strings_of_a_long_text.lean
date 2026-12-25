import Lean
/-!
spec 023 FR115: how long a string literal takes to read doesn't depend on the text behind it. In this version Lean's parser asks of
each one whether it has an escape (`strLitFnAux` drops a flag behind one), and slean looked for the first `\` up to the end of the
text: a text without any took a time that grows with the square of its size (40,000 strings in 8 MB: 130 s, and 0.7 s without
that). So a text twice as long is read here, which may take about twice as long and not four times.
-/

open Lean Parser

def words : String := "a sentence of a law, which goes on for a while and has no escape in it, and then it goes on"

/-- `[" … ", " … ", …]` with `n` strings. -/
def listOf (n : Nat) : String :=
  "[" ++ ", ".intercalate ((List.range n).map fun i => s!"\"{i}: {words}, {words}\"") ++ "]"

/-- The least time of five that reading `text` takes, and how many strings it has. -/
def leastTime (env : Environment) (text : String) : IO (Nat × Nat) := do
  let mut least := none
  let mut strings := 0
  for _ in [0:5] do
    let start ← IO.monoNanosNow
    let .ok stx := runParserCategory env `term text | throw (.userError "not a term")
    strings := stx[1].getSepArgs.size
    let time := (← IO.monoNanosNow) - start
    least := some (least.elim time (min time))
  return (least.getD 0, strings)

run_meta do
  let env ← getEnv
  let mut said := ""
  -- (On a full machine the longer text may not have had a quiet moment: what looks like more is asked again.)
  for _ in [0:3] do
    let (one, n) ← leastTime env (listOf 5000)
    let (two, m) ← leastTime env (listOf 10000)
    said := s!"{n} and {m} strings: {if two < 3 * one then "linear" else "more than linear"}"
    if two < 3 * one then break
  logInfo said

-- An escape in one string alone, in the first or in the last, and what is read behind it.
run_meta do
  for text in [r#"["a\nb", "c", "d"]"#, r#"["a", "c", "d\\"]"#, r#"["a", "c\"", "d"] "#] do
    match runParserCategory (← getEnv) `term text with
    | .ok stx => logInfo m!"{stx[1].getSepArgs.map (·.isStrLit?)}"
    | .error e => logInfo e
