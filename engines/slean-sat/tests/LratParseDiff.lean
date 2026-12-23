/-
The Lean side of slean-sat's parser differential test (`tests/lean_diff.rs`): reads inputs framed
as a 4-byte little-endian length then the bytes, runs Lean's own `LRAT.parseLRATProof` on each and
prints its actions one per line in the form of `slean_sat::lrat::format::Recorder`, or `E` and the
error when it fails, then `=`.
-/
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Tactic.BVDecide

def nats (xs : Array Nat) : String :=
  String.join (xs.toList.map (s!" {·}"))

def ints (xs : Array Int) : String :=
  String.join (xs.toList.map (s!" {·}"))

def line : LRAT.IntAction → String
  | .addEmpty id hints => s!"e {id} ;" ++ nats hints
  | .addRup id c hints => s!"r {id} ;" ++ ints c ++ " ;" ++ nats hints
  | .addRat id c p hints rat =>
    s!"t {id} ;" ++ ints c ++ s!" ; {p.1} {if p.2 then 1 else 0} ;" ++ nats hints ++
      String.join (rat.toList.map fun (r, hs) => s!" ; {r}" ++ nats hs)
  | .del ids => "d" ++ nats ids

def u32At (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + b[i+1]!.toNat * 256 + b[i+2]!.toNat * 65536 + b[i+3]!.toNat * 16777216

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readBinFile args[0]!
  let out ← IO.getStdout
  let mut i := 0
  while i < input.size do
    let n := u32At input i
    let bytes := input.extract (i + 4) (i + 4 + n)
    i := i + 4 + n
    match LRAT.parseLRATProof bytes with
    | .ok actions =>
      for a in actions do
        out.putStrLn (line a)
    | .error e => out.putStrLn s!"E {e}"
    out.putStrLn "="
