module
import Low2

/-! What the functions of `Low2` compute, for files that can't name them. -/

namespace B

@[noinline] public def numbers (n : Nat) : List Nat :=
  [helper n, (unboxed n.toUInt64).toNat, unused "" n, slow n, big.toNat, plain]
@[noinline] public def lists (n : Nat) : List (List Nat) := [each [n, n + 1], table]
@[noinline] public def strings (n : Nat) : List String := [word n, word (n + 1), toString ({ a := n, b := n } : Pair)]
@[noinline] public def funs (_ : Unit) : List (Nat → Nat) :=
  [helper, unused "", slow, fun n => (unboxed n.toUInt64).toNat, fun n => n + table.length + helper 0]
@[noinline] public def funsOfWords (_ : Unit) : List (UInt64 → UInt64) := [unboxed, fun n => unboxed (n + 1)]
@[noinline] public def loop (n : Nat) : Nat :=
  (List.range n).foldl (fun s i => (s + helper i + (word i).length + (unboxed i.toUInt64).toNat) % 1009) 0
@[noinline] public def count (n : Nat) : IO Nat := do
  counter.modify (· + n)
  counter.get

end B
