import Lean

/-!
spec 014 FR76: a chain of `let`s, each using the one before it and an earlier one, is elaborated in
time that grows with its length. (With all the `let`s of a chain under one hash, 200 took 1.6
seconds, 300 took 16 and 400 more than a minute.)
-/

open Lean Elab Command

/-- `def <name> (x y : UInt64) : UInt64 := let v0 := x ^^^ y; …; v<n-1>`, its operations and the
earlier `let` each one uses drawn from a fixed sequence. -/
def chain (name : String) (n : Nat) : String := Id.run do
  let mut src := s!"def {name} (x y : UInt64) : UInt64 :=\n  let v0 := x ^^^ y\n"
  let mut seed := 7
  for i in [1:n] do
    seed := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let a := s!"v{i - 1}"
    let b := s!"v{seed / 2 ^ 32 % i}"
    let value := match seed / 2 ^ 20 % 5 with
      | 0 => s!"{a} * {seed}"
      | 1 => s!"({a} ^^^ {seed}) - {b}"
      | 2 => s!"{a} ^^^ ({b} >>> {seed / 2 ^ 40 % 63 + 1})"
      | 3 => s!"{a} + ({b} <<< {seed / 2 ^ 40 % 63 + 1})"
      | _ => s!"if {b} % 3 == 0 then {a} + {b} else {a} ^^^ {b}"
    src := src ++ s!"  let v{i} := {value}\n"
  src ++ s!"  v{n - 1}"

/-- The milliseconds the elaboration of a chain of `n` `let`s takes. -/
def time (name : String) (n : Nat) : CommandElabM Nat := do
  let .ok stx := Parser.runParserCategory (← getEnv) `command (chain name n) | throwError "parse"
  let start ← IO.monoMsNow
  elabCommand stx
  return (← IO.monoMsNow) - start

set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd
  let short ← time "short" 100
  let long ← time "long" 300
  -- three times the `let`s: about four times as long, with room for a loaded machine
  if long > 2000 + 20 * short then
    throwError "100 `let`s took {short} ms, 300 took {long} ms"

#eval (short 1 2, long 1 2)
