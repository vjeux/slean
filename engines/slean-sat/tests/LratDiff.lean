/-
The Lean side of slean-sat's differential test (`tests/lean_diff.rs`): reads checker inputs in
the line format of `slean_sat::lrat::model::Case::to_lines` and prints, for each, the verdict of
Lean's own compiled `Std.Tactic.BVDecide.LRAT.check` as `1` or `0`, all on one line.
-/
import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat Std.Tactic.BVDecide

def words (s : String) : List String :=
  (s.splitOn " ").filter (· ≠ "")

def nums (s : String) : Array Nat :=
  (words s).toArray.map String.toNat!

def ints (s : String) : Array Int :=
  (words s).toArray.map String.toInt!

def parseClause (line : String) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals <| (words line).tail.map fun w =>
    match w.splitOn ":" with
    | [a, p] => (a.toNat!, p == "1")
    | _ => panic! s!"bad literal {w}"

def parseAction (line : String) : LRAT.IntAction :=
  let parts := line.splitOn ";"
  match words parts[0]! with
  | ["e", id] => .addEmpty id.toNat! (nums parts[1]!)
  | ["r", id] => .addRup id.toNat! (ints parts[1]!) (nums parts[2]!)
  | ["t", id] =>
    let p := words parts[2]!
    let groups := (parts.drop 4).toArray.map fun g =>
      let ns := nums g
      (ns[0]!, ns.extract 1 ns.size)
    .addRat id.toNat! (ints parts[1]!) (p[0]!.toNat!, p[1]! == "1") (nums parts[3]!) groups
  | "d" :: ids => .del (ids.toArray.map String.toNat!)
  | _ => panic! s!"bad line {line}"

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile args[0]!
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut proof : Array LRAT.IntAction := #[]
  let mut out := ""
  for line in input.splitOn "\n" do
    if line == "end" then
      out := out.push (if LRAT.check proof { clauses } then '1' else '0')
      clauses := #[]
      proof := #[]
    else if line.startsWith "c" then
      clauses := clauses.push (parseClause line)
    else if line != "" then
      proof := proof.push (parseAction line)
  IO.println out
