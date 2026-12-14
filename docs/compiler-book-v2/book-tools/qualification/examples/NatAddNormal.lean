import Lean.CompactedRegion
import Lean
/-! Normal typed storage example for the book; never alter input bytes. -/
open Lean
unsafe def main : IO Unit := do
  let dest : System.FilePath := "book-tools/.build/referee/compact-proof/NatAdd.region"
  let _ ← CompactedRegion.save dest `NatAdd `Nat.add #[] none
  let bytes ← IO.FS.readBinFile dest
  let (n, region) ← CompactedRegion.read (α := Name) dest #[]
  let (n2, second) ← CompactedRegion.read (α := Name) dest #[]
  unless n == `Nat.add && n2 == n && bytes.size == 240 do throw <| IO.userError "unexpected normal Name round trip"
  IO.println s!"stock v4.36, ordinary core Name: {n}; bytes={bytes.size}; region sizes={region.size}/{second.size}; file-mapped={region.isMemoryMapped}/{second.isMemoryMapped}; two typed results={n == n2}; root hash={n.hash}; prefix hash={(`Nat).hash}; module key hash={(`NatAdd).hash}"
