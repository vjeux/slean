import Lean
/-!
spec 027 FR26: `grind` with 1,600 hypotheses, in memory that grows with what it finds. It keeps the goal that each of its steps began
with, for the case that the step runs out of heartbeats or depth. Lean's goal is made of persistent maps, so that two goals share what
they have in common. slean's was one store until Dec 24, 2026, which each step copied whole: 2.4 GB here, and 8.7 GB with twice as many
hypotheses, where stock Lean needs 0.6.
-/
open Lean Elab Command

/-- The most memory this process has held, in MiB; 0 where the system has no such file. -/
def peak : IO Nat := do
  let path : System.FilePath := "/proc/self/status"
  unless ← path.pathExists do return 0
  let some line := (← IO.FS.lines path).find? (·.startsWith "VmHWM:") | return 0
  return (line.toList.filter Char.isDigit |> String.ofList).toNat! / 1024

/-- Elaborates `text`, and says whether it took less than `most` MiB on top of the most that the process held before it. -/
def within (most : Nat) (text : String) : CommandElabM Unit := do
  let before ← peak
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `command text
  elabCommand stx
  let more := (← peak) - before
  logInfo m!"{if more < most then s!"in less than {most} MiB more" else s!"{more} MiB more"}"

def vars (n : Nat) : String := " ".intercalate ((List.range (n + 1)).map fun i => s!"a{i}")
def facts (n : Nat) : String := " ".intercalate ((List.range n).map fun i => s!"(h{i} : f a{i} = a{i + 1})")

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

-- A chain, closed by one instance for each of its steps.
#eval within 1200 s!"example (f : Nat → Nat) ({vars 1600} : Nat) {facts 1600} (g : ∀ x, f (f x) = f x) : a1 = a1600 := by
  grind (splits := 0) (ematch := 20) (gen := 20) (instances := 100000)"

-- Cases share what was there before them: two for each of 40 disjunctions, after 400 facts.
def splits (n : Nat) : String := " ".intercalate ((List.range n).map fun i => s!"(d{i} : a{i} = 7 ∨ a{i} = a{i + 100})")

#eval within 1200 s!"example (f : Nat → Nat) ({vars 400} : Nat) {facts 400} {splits 40} (g : a40 ≠ 7) : a40 = f a39 := by
  grind (splits := 60)"

-- And a goal that's left has all of its facts, whichever case it was left in.
#eval within 1200 s!"example (f : Nat → Nat) ({vars 30} : Nat) {facts 30} (d : a0 = 7 ∨ a0 = 8) : a30 = 9 := by
  grind"
