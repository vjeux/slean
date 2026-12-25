import Registers
/-!
slean's check of registers beside the proved one: each line of its log `registers` is a function, or a copy of one with a fault planted
in the places that its variables were given: the kind of fault, whether a path taken at random read a wrong value (`stray`), what slean's
check says, and the function and what its blocks rely on as numbers. Here the proved check answers, on the same numbers.
-/
open Registers

abbrev P := StateM (List Nat)

def num : P Nat := modifyGet fun
  | n :: ns => (n, ns)
  | [] => (0, [])

def many (p : P α) : P (List α) := do
  let n ← num
  let mut out := #[]
  for _ in [0:n] do out := out.push (← p)
  return out.toList

def place : P Place := do
  if (← num) == 0 then return .reg (← num)
  return .slot (← num) (← num)

def ask : P Ask := do
  let (k, n) := (← num, ← num)
  return match k with
    | 0 => .any
    | 1 => .reg
    | 2 => .slot
    | 3 => .fixed n
    | 4 => .under n
    | _ => .like n

def use : P Use := return { var := ← num, place := ← place, late := (← num) == 1, kind := ← num, asks := ← ask }
def def' : P Def := return { var := ← num, place := ← place, early := (← num) == 1, kind := ← num, asks := ← ask }

def step : P Step := do
  if (← num) == 0 then return .move (← place) (← place)
  return .inst { id := ← num, uses := ← many use, defs := ← many def', spoiled := ← many place }

def edge : P Edge := return { to := ← num, gives := ← many (return (← num, ← num)) }
def func : P Func := return { regs := ← many num, slots := ← num, blocks := ← many (return { steps := ← many step, next := ← many edge }) }
def facts : P (List Facts) := many (many (return (← place, ← num)))

def numbers (s : String) : Except String (List Nat) := do
  let mut out := #[]
  for w in s.splitOn " " do
    if w != "" then
      let some n := w.toNat? | throw s!"no number: {w}"
      out := out.push n
  return out.toList

def main (files : List String) : IO UInt32 := do
  let mut (read, yes, differ) := (0, 0, 0)
  for f in files do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let l := (l.dropEndWhile (· == '\n')).toString
      let kind :: stray :: said :: _ := l.splitOn " " | IO.println s!"unreadable: {l.take 80}"; return 1
      if said == "unread" then continue
      let ns ← IO.ofExcept (numbers (l.drop (kind.length + stray.length + said.length + 3)).toString)
      let ((g, known), rest) := (do return (← func, ← facts) : P (Func × List Facts)).run ns
      unless rest.isEmpty do IO.println s!"unreadable: {rest.length} numbers left"; return 1
      let mine := if check g known then "yes" else "no"
      read := read + 1
      if mine == "yes" then yes := yes + 1
      if mine != said then
        differ := differ + 1
        if differ ≤ 8 then IO.println s!"DIFFERENT, {kind}: slean {said}, Lean {mine}, {g.blocks.length} blocks"
  IO.println s!"{read} functions: {yes} yes; {differ} differ"
  return if differ == 0 then 0 else 1
