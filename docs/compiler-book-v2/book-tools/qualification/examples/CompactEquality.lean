import Lean.CompactedRegion
import Lean
/-! Reviewer-only stock test: compact only ordinary Lean values produced here, using the same root type on write and read. -/
open Lean
private def here : System.FilePath := "book-tools/.build/referee/compact-proof"
@[noinline] private def emptyAt (cap : Nat) : Array Nat := Array.emptyWithCapacity cap
@[noinline] private def nameAt (i : Nat) : Name := Name.str .anonymous ("book" ++ toString i)
@[noinline] private def nameAgain (i : Nat) : Name := Name.str .anonymous (String.ofList ("book" ++ toString i).toList)
private def require (p : Bool) (s : String) : IO Unit := unless p do throw <| IO.userError s
unsafe def main : IO Unit := do
  IO.FS.createDirAll here
  let cap := (← IO.monoMsNow) % 8 + 1
  let a := emptyAt cap
  let b := emptyAt (cap+1)
  let c := emptyAt (cap+2)
  require (!ptrEq a b && !ptrEq a c && !ptrEq b c && a == b && b == c) "fresh inputs weren't three distinct equal arrays"
  let sharedPath := here / "shared.region"
  let freshPath := here / "fresh.region"
  let diffPath := here / "unequal.region"
  let _ ← CompactedRegion.save sharedPath `BookArrays #[a,a,a] #[] none
  let _ ← CompactedRegion.save freshPath `BookArrays #[a,b,c] #[] none
  let _ ← CompactedRegion.save diffPath `BookArrays #[a,b,c.push 7] #[] none
  let sharedBytes ← IO.FS.readBinFile sharedPath
  let freshBytes ← IO.FS.readBinFile freshPath
  let unequalBytes ← IO.FS.readBinFile diffPath
  require (sharedBytes == freshBytes && sharedBytes != unequalBytes) "shared/fresh files differ, or unequal-value control did not differ"
  let (xs, region) ← CompactedRegion.read (α := Array (Array Nat)) freshPath #[]
  require (xs.size == 3 && ptrEq xs[0]! xs[1]! && ptrEq xs[1]! xs[2]!) "equal arrays in one saved root not shared on read"
  IO.println s!"arrays: three distinct and equal before; one child on read. Shared/fresh files byte-identical ({freshBytes.size} B); unequal control differs. Region size {region.size}."
  let n := nameAt cap; let m := nameAgain cap
  require (!ptrEq n m && n == m) "name inputs not distinct and equal"
  let pn := here / "names.region"
  let _ ← CompactedRegion.save pn `BookNames #[n,m] #[] none
  let (ys, nr) ← CompactedRegion.read (α := Array Name) pn #[]
  require (ys.size == 2 && ptrEq ys[0]! ys[1]!) "equal Name constructors not shared upon read"
  IO.println s!"names: distinct and equal before; one shared Name on read ({nr.size} B)."
