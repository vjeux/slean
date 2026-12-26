import WideInts
open WideInts

/-!
`tie TRACE`: what slean-rt's `Int`s and `Nat`s in 128 bits (`engines/slean-rt/src/nat.rs`) gave, computed again by the functions that
`WideInts.lean` proves right, and by Lean's own definitions. `numbers_in_128_bits_are_the_proved_ones`, in that file, writes the trace: a line
for each operation on two numbers, as the runtime holds them, with what it answered, or `-` where that has no room.
-/

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

/-- `s N` for a small number, by the 64 bits of it; `+` or `-` and the digits for any other: `+ 5 7`. -/
def num! (w : String) : IO Num := do
  match (w.splitOn " ").filter (· != "") with
  | ["s", n] => return .small (BitVec.ofNat 64 (← nat! n))
  | "+" :: ds => return .big false (← ds.mapM fun d => return BitVec.ofNat 64 (← nat! d))
  | "-" :: ds => return .big true (← ds.mapM fun d => return BitVec.ofNat 64 (← nat! d))
  | _ => throw (.userError s!"no number: {w}")

def op! : String → IO Op
  | "neg" => return .neg | "add" => return .add | "sub" => return .sub | "mul" => return .mul
  | "div" => return .div | "mod" => return .mod | "ediv" => return .ediv | "emod" => return .emod
  | w => throw (.userError s!"no operation: {w}")

/-- The digits of a number that isn't below 0, as `mag` has them in `nat.rs`. -/
def digits! : Num → IO (List (BitVec 64))
  | .small n => return if n == 0 then [] else [n]
  | .big false ds => return ds
  | .big true _ => throw (.userError "no digits of one below 0")

/-- `le` and `lt` of two that have room -/
def comparison (what : String) (a b : Num) : Option Bool := do
  let (x, y) := (← wide a, ← wide b)
  return if what == "le" then x.sle y else x.slt y

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut (steps, room, wrong) := (0, 0, 0)
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let [what, a, b, said] := line.splitOn "," | throw (.userError s!"what is {line}?")
    let (x, y) := (← num! a, ← num! b)
    let right ← if what == "le" || what == "lt" then
        let value : Bool := if what == "le" then x.toInt ≤ y.toInt else x.toInt < y.toInt
        match comparison what x y with
        | none => pure (said == "-")
        | some r => pure (said == toString r && r == value)
      else if what == "natdiv" || what == "natmod" then do
        let op : NatOp := if what == "natdiv" then .div else .mod
        let (x, y) := (← digits! x, ← digits! y)
        match inWideMag op x y with
        | none => pure (said == "-")
        | some n => pure (said == toString (magnitude n) && magnitude n == op.lean (magnitude x) (magnitude y))
      else do
        let op ← op! what
        match inWide op x y with
        | none => pure (said == "-")
        | some n => pure (said == toString n.toInt && n.toInt == op.lean x.toInt y.toInt)
    steps := steps + 1
    if said != "-" then room := room + 1
    unless right do
      wrong := wrong + 1
      IO.println s!"wrong: {line}"
  IO.println s!"{steps} operations, {room} in 128 bits; {wrong} differ"
  return if wrong == 0 then 0 else 1
