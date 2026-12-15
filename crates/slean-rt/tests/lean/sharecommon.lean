import Std.Data.HashMap
import Std.Data.HashSet

/-! Maximal sharing on the runtime: `ShareCommon.shareCommon'` (local tables) and
`ShareCommon.State.shareCommon` (state in `Std.HashMap`s, like `Lean.ShareCommon.objectFactory`),
checked through pointer equality: lists, arrays, strings, big numbers, scalar fields, byte arrays,
and closures (kept as they are). -/

open ShareCommon

def objectFactory :=
  StateFactory.mk {
    Map := Std.HashMap, mkMap := (Std.HashMap.emptyWithCapacity ·), mapFind? := (·.get?), mapInsert := (·.insert)
    Set := Std.HashSet, mkSet := (Std.HashSet.emptyWithCapacity ·), setFind? := (·.get?), setInsert := (·.insert)
  }

structure P where
  a : Nat
  b : UInt64
  c : Float
  d : String
deriving Repr

def same (x y : α) : Bool := unsafe ptrAddrUnsafe x == ptrAddrUnsafe y

@[noinline] def mkList (n : Nat) : List Nat := (List.range n).map (· + 1)
/-- The same values as `mkList`, computed differently (so the compiler cannot share the calls). -/
@[noinline] def mkList' (n : Nat) : List Nat := (List.range (n + 1)).tail
@[noinline] def mkArr (n : Nat) : Array (List Nat) := #[mkList n, mkList n, mkList (n + 1)]
@[noinline] def mkStr (n : Nat) : String := String.ofList (List.replicate n 'x')
@[noinline] def mkBig (n : Nat) : Nat := 2 ^ (100 + n)
@[noinline] def mkP (n : Nat) : P := { a := n, b := n.toUInt64 * 7, c := n.toFloat / 2, d := mkStr n }
@[noinline] def mkBytes (n : Nat) : ByteArray := ⟨(List.range n).map (·.toUInt8) |>.toArray⟩
@[noinline] def mkStr' (n : Nat) : String := (mkStr (n + 1)).drop 1 |>.toString
@[noinline] def mkBig' (n : Nat) : Nat := 2 * 2 ^ (99 + n)
@[noinline] def mkBytes' (n : Nat) : ByteArray := (mkBytes (n + 1)).extract 0 n

def quick : IO Unit := do
  let x := (mkList 3, mkList' 3)
  IO.println s!"lists before: {same x.1 x.2}"
  IO.println s!"strings before: {same (mkStr 5) (mkStr' 5)} big numbers before: {same (mkBig 1) (mkBig' 1)}"
  let y := ShareCommon.shareCommon' x
  IO.println s!"lists after: {same y.1 y.2} {y.1}"
  let a := ShareCommon.shareCommon' (mkArr 2)
  IO.println s!"array elems: {same a[0]! a[1]!} {same a[0]! a[2]!} {a}"
  let s := ShareCommon.shareCommon' (mkStr 5, mkStr' 5, mkStr 6)
  IO.println s!"strings: {same s.1 s.2.1} {same s.1 s.2.2}"
  let b := ShareCommon.shareCommon' (mkBig 1, mkBig' 1, mkBig 2)
  IO.println s!"big numbers: {same b.1 b.2.1} {same b.1 b.2.2} {b.1}"
  let p := ShareCommon.shareCommon' (mkP 4, mkP 4, mkP 5)
  IO.println s!"structures: {same p.1 p.2.1} {same p.1 p.2.2} {repr p.1}"
  let bs := ShareCommon.shareCommon' (mkBytes 4, mkBytes' 4)
  IO.println s!"byte arrays: {same bs.1 bs.2} {bs.1}"
  let f : Nat → Nat := fun n => n + (mkList 2).length
  let g := ShareCommon.shareCommon' (f, f)
  IO.println s!"closures: {same g.1 g.2} {g.1 1}"

def stateful : ShareCommonT objectFactory IO Unit := do
  let x ← shareCommonM (mkList 4)
  let y ← shareCommonM (mkList' 4)
  let z ← shareCommonM (mkList 5)
  IO.println s!"state lists: {same x y} {same x z} {x}"
  let p ← shareCommonM (mkP 7, mkP 7)
  IO.println s!"state structures: {same p.1 p.2}"
  let q ← shareCommonM (mkP 7)
  IO.println s!"state across calls: {same p.1 q}"
  let b ← shareCommonM [mkBig 3, mkBig' 3]
  IO.println s!"state big numbers: {same b[0]! b[1]!}"

def main : IO Unit := do
  quick
  stateful.run
