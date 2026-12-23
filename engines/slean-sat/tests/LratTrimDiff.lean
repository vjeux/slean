/-
The Lean side of slean-sat's trim differential test (`tests/lean_diff.rs`): reads LRAT proofs framed
as a 4-byte little-endian length then the bytes, and prints for each what `bv_decide`'s
`LratCert.ofFile` computes from it, `LRAT.lratProofToString proof` then `~` then (trimming on)
`LRAT.lratProofToString (LRAT.trim proof)`, or `T` and the error when `trim` fails, then `~` and
the bytes of `LRAT.lratProofToBinary proof`; or `P` (Lean's parser fails); then `=`.
-/
import Std.Tactic.BVDecide.LRAT.Parser
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

open Std.Tactic.BVDecide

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
    | .error _ => out.putStrLn "P"
    | .ok proof =>
      out.putStr (LRAT.lratProofToString proof)
      out.putStrLn "~"
      match Lean.Meta.Tactic.BVDecide.LRAT.trim proof with
      | .error e => out.putStrLn s!"T {e}"
      | .ok trimmed => out.putStr (LRAT.lratProofToString trimmed)
      out.putStrLn s!"~\n{(LRAT.lratProofToBinary proof).toList}"
    out.putStrLn "="
