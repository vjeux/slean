import TasksAsLeans.Abs
import Search.Small

/-! # Whether official Lean follows each step of slean's, by steps of its own (as a test; it's proved in `TasksAsLeans`) -/

namespace Tasks
namespace Small

/-- Whether official Lean gets from `a` to `b` by its own steps, `most` states looked at; and after how many. -/
def related (a b : State Mem L Unit) (most : Nat) : Option Nat := Id.run do
  let goal := key b
  let mut seen : Std.HashSet String := {}
  let mut todo : Array (State Mem L Unit × Nat) := #[(a, 0)]
  seen := seen.insert (key a)
  let mut at_ := 0
  while h : at_ < todo.size do
    let (s, n) := todo[at_]
    at_ := at_ + 1
    if key s == goal then return some n
    if at_ > most then return none
    for (_, s') in officialNexts s do
      let k := key s'
      if !seen.contains k then
        seen := seen.insert k
        todo := todo.push (s', n + 1)
  return none

/-- All steps of slean's from here on: how many, how many of them official Lean doesn't follow, and the first of these. -/
def follows (n : Nat) (ops : List Op) (most : Nat) (search : Nat := 4000) : Option (Nat × Nat × Nat × Option (String × String × String)) := Id.run do
  let s := slean n ops
  let mut seen : Std.HashSet String := {}
  let mut todo := #[s]
  seen := seen.insert (keyRing s)
  let mut at_ := 0
  let mut (steps, bad, longest) := (0, 0, 0)
  let mut first := none
  while h : at_ < todo.size do
    let s := todo[at_]
    at_ := at_ + 1
    if overRing s then continue
    let a := s.s.abs prog
    for (_, s') in nexts s do
      steps := steps + 1
      let b := s'.s.abs prog
      match related a b search with
      | some n => longest := max longest n
      | none =>
        bad := bad + 1
        if first.isNone then first := some (keyRing s, keyRing s', key a ++ "  ->  " ++ key b)
      let k := keyRing s'
      if !seen.contains k then
        if seen.size ≥ most then return none
        seen := seen.insert k
        todo := todo.push s'
  return some (steps, bad, longest, first)

end Small
end Tasks
