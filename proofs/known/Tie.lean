import Known
/-!
slean's check of tests that were left out beside the proved one: each line of its log `known` is a function that something was left out of, or a
copy of one with a fault planted: the kind of fault, whether a run did otherwise than the function before (`stray`), what slean's check says,
and both functions as numbers, with what's said of the new one. Here the proved check answers, on the same numbers.
-/
open Known

abbrev P := StateM (List Nat)

def num : P Nat := modifyGet fun
  | n :: ns => (n, ns)
  | [] => (0, [])

def many (p : P α) : P (List α) := do
  let n ← num
  let mut out := #[]
  for _ in [0:n] do out := out.push (← p)
  return out.toList

def pair (p : P α) (q : P β) : P (α × β) := return (← p, ← q)
def edge : P Edge := return { to := ← num, gives := ← many num }

def op : P Op := do
  match ← num with
  | 0 => return .iconst (← num)
  | 1 => return .add
  | 2 => return .sub
  | 3 => return .subOver
  | 4 => return .addOver
  | 5 => return .and
  | 6 => return .or
  | 7 => return .shr
  | 8 => return .eq
  | 9 => return .ne
  | 10 => return .lt
  | 11 => return .le
  | 12 => return .gt
  | 13 => return .ge
  | 14 => return .extend
  | 15 => return .reduce
  | 16 => return .select
  | _ => return .other

def inst : P Inst := return { id := ← num, op := ← op, w := ← num, r := ← many num, reads := ← many num, writes := ← many num }

def last : P Last := do
  match ← num with
  | 0 => return .jump (← edge)
  | 1 => return .branch (← num) (← edge) (← edge)
  | 2 => return .ret (← many num)
  | _ => return .other (← inst) (← many edge)

def func : P Func := many do
  if (← num) == 0 then return none
  return some { params := ← many num, insts := ← many inst, last := ← last }

def fact : P Fact := return { lo := ← num, hi := ← num, odd := match ← num with | 0 => some false | 1 => some true | _ => none }

def stands : P (Option Stands) := do
  if (← num) == 0 then return none
  return some { old := ← num, asks := (← num) == 1, names := ← many (pair num num), facts := ← many (pair num fact) }

/-- Both functions, and what's said of the new one. (Which variables are extra, and how many bits each has, is asked again and again.) -/
def ctx : P Ctx := do
  let (old, new) := (← func, ← func)
  let (widths, extra) := ((← many num).toArray, (← many num).toArray)
  return { old, new, X := fun v => extra.getD v 0 == 1, T := fun v => widths.getD v 0, stands := ← many stands }

def numbers (s : String) : Except String (List Nat) := do
  let mut out := #[]
  for w in s.splitOn " " do
    if w != "" then
      let some n := w.toNat? | throw s!"no number: {w}"
      out := out.push n
  return out.toList

def main (args : List String) : IO UInt32 := do
  let "known" :: files := args | IO.println "known, and logs"; return 1
  let mut (read, yes, differ) := (0, 0, 0)
  for f in files do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let l := (l.dropEndWhile (· == '\n')).toString
      let kind :: stray :: said :: _ := l.splitOn " " | IO.println s!"unreadable: {l.take 80}"; return 1
      let ns ← IO.ofExcept (numbers (l.drop (kind.length + stray.length + said.length + 3)).toString)
      let ((entry, C), rest) := (do return (← num, ← ctx) : P (Nat × Ctx)).run ns
      unless rest.isEmpty do IO.println s!"unreadable: {rest.length} numbers left"; return 1
      let mine := if C.check entry then "yes" else "no"
      read := read + 1
      if mine == "yes" then yes := yes + 1
      if mine != said then
        differ := differ + 1
        IO.println s!"DIFFERENT {kind} {stray}: slean says {said}, the proved check {mine}"
  IO.println s!"{read} functions: {yes} yes; {differ} differ"
  return if differ == 0 then 0 else 1
