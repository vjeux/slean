import Lean
import Std
/-!
Constants of `Std` in a program that has all of `Lean` as well (spec 035 FR50): the program's own code reads them from slean's
`libleanshared`, whose initializers have to have computed them. Those of 59 modules that slean itself needs nothing of did nothing until
Dec 26, 2026: the first line below ended the program with a segmentation fault.
-/
open Std.Internal.UV.System

/-- (that the program needs `Lean`) -/
def named (n : Lean.Name) : String := toString (n ++ `there)

deriving instance Repr for Std.Time.Weekday

def main (args : List String) : IO Unit := do
  let n := args.length
  let c : CPUInfo := if n > 5 then { (default : CPUInfo) with model := "x" } else default
  IO.println (repr c)
  IO.println (repr (default : UnameInfo))
  IO.println (repr { (default : RUsage) with maxRSS := n.toUInt64 })
  IO.println (named `here)
  IO.println s!"{compare (Int16.ofNat n) 3 == .lt} {compare (Int64.ofNat n) 3 == .gt} {(default : Ordering) == .lt}"
  IO.println (repr (default : Std.Time.Weekday))
  -- functions that slean itself needs nothing of
  let m : Std.HashMap Nat String := .ofList ((List.range (n + 4)).map fun i => (i, toString (i * i)))
  let t : Std.TreeMap String Nat := .ofList [("b", n), ("a", 2)]
  IO.println s!"{(m.toList.mergeSort fun a b => a.1 ≤ b.1)} {t.toList} {(Array.range (n + 3)).reverse}"
  IO.println s!"{(BitVec.ofNat 12 (n + 5)).rotateLeft 3} {"a,b;c".splitOn ","} {(n + 10).toDigits 2}"

#eval main []
