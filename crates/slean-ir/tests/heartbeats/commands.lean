import Lean
open Lean Elab Command

/-! Heartbeats of commands that run the IR interpreter, for comparing interpreters. -/

elab "#hb " c:command : command => do
  let h0 ← IO.getNumHeartbeats
  elabCommand c
  let h1 ← IO.getNumHeartbeats
  logInfo m!"heartbeats: {h1 - h0}"

def fib : Nat → Nat
  | 0 => 0 | 1 => 1 | n+2 => fib n + fib (n+1)

def strs (n : Nat) : List String := (List.range n).map (fun i => s!"item {i}")

#hb #eval fib 15
#hb #eval (strs 50).length
#hb #eval "abc" ++ "def"
#hb #eval (12345678901234567890123 : Nat) * 3

syntax "myterm" : term
macro_rules | `(myterm) => `(42 + 1)
#hb #eval myterm

elab "myelab" : term => do
  return mkNatLit 7
#hb #eval myelab + 1

#hb example : True := by trivial
#hb def g (x : Nat) : Nat := x + 1
#hb #eval g 3
#hb #eval (List.range 100).foldl (· + ·) 0
