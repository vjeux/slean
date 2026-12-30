import Registers
import Moves
import Slots
/-!
slean's checks of registers, of moves and of slots beside the proved ones. Each line of its log `registers` is a function, or a copy of one with a
fault planted in the places that its variables were given: the kind of fault, whether a path taken at random read a wrong value (`stray`),
what slean's check says, and the function and what its blocks rely on as numbers. Of its log `moves` a line has the function as the register
allocator left it, what became of each move, what is so where each block begins, and the function as it's compiled; of its log `frame-slots` the
function before and as it's compiled, and what is needed where each block begins, with the slot that it's in. Here the proved checks
answer, on the same numbers: `tie registers LOG…`, `tie moves LOG…`, `tie frame-slots LOG…`.
-/
open Registers

deriving instance BEq for Inst, Step, Edge, Block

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

/-- What the proved check says of a line of the log `registers`. -/
def registers : P Bool := return check (← func) (← facts)

/-- What became of the moves in `steps`, by the numbers `ns` for the function's, and the numbers left. -/
def fatesOf (steps : List Step) (ns : List Nat) : List Moves.Fate × List Nat :=
  let (fates, ns) := steps.foldl (init := (#[], ns)) fun
    | (fates, n :: ns), .move _ _ => (fates.push (match n with | 0 => .stays | 1 => .goes | r + 2 => .takes r), ns)
    | (fates, ns), _ => (fates.push .stays, ns)
  (fates.toList, ns)

/-- What the proved check says of a line of the log `moves`; an error where what is compiled isn't what it speaks of. -/
def moves : P (Except String Bool) := do
  let f ← func
  let _ ← facts
  let g : Moves.Frame := { regs := ← num, places := ← num }
  let mut ns ← many num
  let mut fates := #[]
  for b in f.blocks do
    let (of, left) := fatesOf b.steps ns
    fates := fates.push of
    ns := left
  let mut begins := #[]
  for _ in [0:← num] do
    let mut has := #[]
    for _ in [0:g.places] do
      let regs ← num
      has := has.push ((List.range g.regs).filter regs.testBit)
    begins := begins.push has.toList
  let new ← func
  let _ ← facts
  unless ns.isEmpty do return .error s!"{ns.length} moves in no block"
  unless (Moves.leftIn f fates.toList).blocks == new.blocks do
    return .error "what is compiled isn't the function with what became of its moves"
  return .ok (Moves.check f fates.toList g begins.toList)

/-- What the proved check says of a line of the log `frame-slots`. -/
def slots : P Bool := do
  let f ← func
  let _ ← facts
  let f' ← func
  let _ ← facts
  return Slots.check f f' (← many (many (return (← place, ← place))))

def main (args : List String) : IO UInt32 := do
  let area :: files := args | IO.println "registers, moves or frame-slots, and logs"; return 1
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
      let (says, rest) := (match area with
        | "moves" => moves
        | "frame-slots" => return .ok (← slots)
        | _ => return .ok (← registers)).run ns
      unless rest.isEmpty do IO.println s!"unreadable: {rest.length} numbers left"; return 1
      let mine := match says with
        | .ok says => if says then "yes" else "no"
        | .error why => why
      read := read + 1
      if mine == "yes" then yes := yes + 1
      if mine != said then
        differ := differ + 1
        if differ ≤ 8 then IO.println s!"DIFFERENT, {kind}: slean {said}, Lean {mine}, {ns.length} numbers"
  IO.println s!"{read} functions: {yes} yes; {differ} differ"
  return if differ == 0 then 0 else 1
