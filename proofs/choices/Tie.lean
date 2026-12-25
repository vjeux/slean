import Choices
/-!
slean's check of choices beside the proved one: each line of its log `choices` is a function that choices were written into, or a copy of one
with a fault planted: the kind of fault, whether a run did otherwise than the function before (`stray`), what slean's check says, and both
functions as numbers. Here the proved check answers, on the same numbers.
-/
open Choices

abbrev P := StateM (List Nat)

def num : P Nat := modifyGet fun
  | n :: ns => (n, ns)
  | [] => (0, [])

def many (p : P α) : P (List α) := do
  let n ← num
  let mut out := #[]
  for _ in [0:n] do out := out.push (← p)
  return out.toList

def edge : P Edge := return { to := ← num, gives := ← many num }

def inst : P Inst := do
  let (id, k) := (← num, ← num)
  return { id, kind := if k == 0 then .other else if k == 1 then .total else .choice, reads := ← many num, writes := ← many num }

def last : P Last := do
  match ← num with
  | 0 => return .jump (← edge)
  | 1 => return .branch (← num) (← edge) (← edge)
  | 2 => return .ret (← many num)
  | _ => return .other (← inst) (← many edge)

def func : P Func := many do
  if (← num) == 0 then return none
  return some { params := ← many num, insts := ← many inst, last := ← last }

def numbers (s : String) : Except String (List Nat) := do
  let mut out := #[]
  for w in s.splitOn " " do
    if w != "" then
      let some n := w.toNat? | throw s!"no number: {w}"
      out := out.push n
  return out.toList

def main (args : List String) : IO UInt32 := do
  let "choices" :: files := args | IO.println "choices, and logs"; return 1
  let mut (read, yes, differ) := (0, 0, 0)
  for f in files do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let l := (l.dropEndWhile (· == '\n')).toString
      let kind :: stray :: said :: _ := l.splitOn " " | IO.println s!"unreadable: {l.take 80}"; return 1
      let ns ← IO.ofExcept (numbers (l.drop (kind.length + stray.length + said.length + 3)).toString)
      let ((entry, old, new), rest) := (do return (← num, ← func, ← func) : P (Nat × Func × Func)).run ns
      unless rest.isEmpty do IO.println s!"unreadable: {rest.length} numbers left"; return 1
      let mine := if check old new entry then "yes" else "no"
      read := read + 1
      if mine == "yes" then yes := yes + 1
      if mine != said then
        differ := differ + 1
        if differ ≤ 8 then IO.println s!"DIFFERENT, {kind}: slean {said}, Lean {mine}, {old.length} blocks"
  IO.println s!"{read} functions: {yes} yes; {differ} differ"
  return if differ == 0 then 0 else 1
