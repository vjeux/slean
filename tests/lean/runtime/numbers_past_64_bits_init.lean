import Std
import Init.Grind.Ring.CommSolver
import Init.Grind.AC
import Init.Omega.IntList

/-!
spec 002 FR35: slean's ports of functions of `Init` and `Std` compute with the numbers they are given, of any
size: fuel, indices, shift and rotation amounts, the widths and values of bit vectors, exponents, the
position of a stream over a buffer, a parser's place in its bytes, a channel's capacity.
-/

open Lean.Grind

/-- Numbers around the machine word's limits. -/
def ns : List Nat :=
  [0, 1, 2, 3, 5, 63, 64, 65, 2^32, 2^62, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 1, 2^64, 2^64 + 1, 2^64 + 2,
   2^64 + 64, 2^65 + 3, 2^128, 2^128 + 1]

-- fuel
def s1 : AC.Seq := .cons 1 (.cons 4 (.var 7))
def s2 : AC.Seq := .cons 2 (.cons 4 (.var (2^64)))
#eval ns.map fun n => repr (AC.Seq.unionFuel n s1 s2)
#eval ns.all fun n => n < 6 || AC.Seq.unionFuel n s1 s2 == AC.Seq.union s1 s2
open CommRing
def m1 : Mon := .mult ⟨0, 2⟩ (.mult ⟨3, 2^64⟩ .unit)
def m2 : Mon := .mult ⟨1, 2^64 + 1⟩ (.mult ⟨3, 2^64⟩ .unit)
#eval ns.map fun n => (Mon.mul.go n m1 m2).degree
#eval ns.all fun n => n < 6 || Mon.mul.go n m1 m2 == Mon.mul m1 m2
#eval ns.map fun n => Mon.revlexFuel n m1 m2
def p1 : Poly := .add 3 m1 (.add (2^64) m2 (.num 7))
def p2 : Poly := .add (-3) m1 (.add 5 m2 (.num (-2^64)))
#eval ns.map fun n => repr (Poly.combine.go n p1 p2)
#eval ns.all fun n => n < 6 || Poly.combine.go n p1 p2 == Poly.combine p1 p2
#eval repr (Poly.pow (.add 1 (.mult ⟨2^64, 1⟩ .unit) (.num 1)) 3)
#eval repr (Poly.powC (.add 1 (.mult ⟨2^64, 1⟩ .unit) (.num 1)) 3 (2^64 + 1))

-- indices
open Lean.Omega in
#eval ns.map fun n => IntList.get [1, 2, 3, -4] n
open Lean.Omega in
#eval (ns.filter (· < 100)).map fun n => (IntList.set [1, 2, 3, -4] n (2^64)).length

-- bit vectors: amounts
def b : BitVec 130 := 0x2_0000_0000_0000_0001_8000_0000_0000_0003#130
#eval (ns.filter (· < 1000)).map fun n => b <<< n
#eval ns.map fun n => b.rotateLeft n
#eval ns.map fun n => b.rotateRight n
#eval ns.map fun n => (b >>> n, b.sshiftRight n)
#eval ns.map fun n => (b.getLsbD n, b.getMsbD n, b.toNat.testBit n)
#eval ns.map fun n => (b.extractLsb' n 70, b.extractLsb' n 3)
#eval ns.map fun n =>
  (BitVec.ofNat 7 n, BitVec.ofNat 64 n, BitVec.ofNat 65 n, BitVec.ofInt 65 (-n), BitVec.ofNatClamp 64 n)
#eval ns.map fun n => (BitVec.ofNat 130 n).clz
#eval ns.map fun n => (BitVec.ofNat 130 n).cpop
#eval ns.map fun n => (BitVec.ofNat 130 n).toHex
#eval ns.map fun n => (BitVec.ofNat 130 n).toInt
#eval ns.map fun n => hash (BitVec.ofNat 130 n)
#eval ns.map fun n => (BitVec.ofNat 130 n).reverse
#eval (BitVec.replicate 5 (5 : BitVec 3), BitVec.replicate 0 (5 : BitVec 3), BitVec.replicate 9 (0 : BitVec 0))

-- wide vectors whose values are small
theorem small {v w : Nat} (h : v < 2^3) (h' : 3 ≤ w) : v < 2^w :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h')
def wide : BitVec (2^64 + 3) := .ofNatLT 5 (small (by decide) (by decide))
#eval ns.map fun n => (wide.getLsbD n, wide.getMsbD n)
#eval (wide.msb, (wide.zeroExtend 7), wide.truncate 2, wide.extractLsb' 1 4, wide == wide, wide.toNat)
-- (`wide.toInt` and `wide.rotateRight 0` need 2^(2^64 + 3), which ends Lean's process)
#eval ((wide >>> 1).toNat, (wide >>> (2^64 : Nat)).toNat, (wide &&& wide).toNat)
#eval ((0#0 ++ wide).toNat, (BitVec.ofNatLT 0 (Nat.two_pow_pos _) ++ wide : BitVec (2^65 + (2^64 + 3))).toNat)

-- fixed widths
#eval ns.map fun n => (Nat.toUInt8 n, Nat.toUInt16 n, Nat.toUInt32 n, Nat.toUInt64 n, Nat.toUSize n)
#eval ns.map fun n =>
  (UInt8.ofNatClamp n, UInt16.ofNatClamp n, UInt32.ofNatClamp n, UInt64.ofNatClamp n, USize.ofNatClamp n)
#eval ns.map fun n => (Int8.ofNat n, Int16.ofNat n, Int32.ofNat n, Int64.ofNat n, ISize.ofNat n)
#eval (ns.filter (· < 100)).map fun n =>
  ((3 : UInt8) ^ n, (3 : UInt16) ^ n, (3 : UInt32) ^ n, (3 : UInt64) ^ n, (3 : USize) ^ n, (3 : Int64) ^ n)
#eval ns.map fun n => (Float.ofNat n, Float32.ofNat n, Float.ofInt (-n), Float32.ofInt (-n))
#eval ns.map fun n => (Float.ofScientific n true 3, Float.ofScientific n false 3, Float32.ofScientific n true 3)
#eval ns.map fun n => (Float.ofScientific 3 true n, Float.ofScientific 3 false n)

-- numbers
#eval ns.map fun (n : Nat) =>
  (Int8.ofInt (-(n : Int)), Int16.ofInt (-(n : Int)), Int32.ofInt (-(n : Int)), Int64.ofInt (-(n : Int)),
   ISize.ofInt (-(n : Int)))
#eval ns.map fun (n : Nat) =>
  (Int8.ofIntTruncate (-(n : Int)), Int16.ofIntTruncate n, Int32.ofIntTruncate (-(n : Int)),
   Int64.ofIntTruncate n, Int64.ofIntTruncate (-(n : Int)), ISize.ofIntTruncate (-(n : Int)))
#eval ns.map fun (n : Nat) =>
  (Float.scaleB 1.0 (n : Int), Float.scaleB 1.0 (-(n : Int)), Float32.scaleB 1.0 (n : Int),
   Float32.scaleB 1.0 (-(n : Int)))
#eval ns.map fun (n : Nat) => (n.log2, n.nextPowerOfTwo)
#eval ns.map fun (n : Nat) =>
  ((7 : Int) ^ (n % 90), Int.toNat (-(n : Int)), Int.natAbs (-(n : Int)), (n : Int) / -3, (n : Int) % -3,
   Int.fdiv n (-3), Int.tdiv n (-3), Int.bmod n 7, Int.bdiv n 7, (-(n : Int)) >>> (3 : Nat), (n : Int).lcm 6,
   (n : Int).gcd 6, (n : Int).sign)
#eval ns.map fun (n : Nat) =>
  ((-7 : Int) >>> n, (7 : Int) >>> n, (n : Rat) / 3, ((n : Rat) / 3).floor, (-(n : Rat) / 3).ceil, mkRat n 6,
   (n : Rat).inv)
#eval ns.map fun (n : Nat) =>
  ((3 : Fin 7) + Fin.ofNat 7 n, Fin.ofNat (2^64 + 1) n, Fin.ofNat (2^64 + 1) n * 3,
   (Fin.ofNat (2^64 + 1) n).rev, (Fin.ofNat (2^64 + 1) n).succ, n.gcd 6, n.lcm 6, n.toDigits 16, n.repr,
   n.toSuperscriptString, n.toSubscriptString)
#eval ns.map fun (n : Nat) =>
  (Nat.toDigits 2 n |>.length, Nat.toDigits (n + 2) (2^64 + 7), (n.digitChar), decide n.isValidChar, n.pred,
   n.min 5, n ^^^ (2^64), n &&& (2^64 - 1), n ||| 1)

-- streams over a buffer whose position is any number
def stream (pos : Nat) : IO Unit := do
  let r ← IO.mkRef { data := "ab\ncd\n".toUTF8, pos : IO.FS.Stream.Buffer }
  let s := IO.FS.Stream.ofBuffer r
  let show' (what : String) : IO Unit := do
    let b ← r.get
    IO.println s!"{pos} {what}: {b.data.toList} at {b.pos}"
  try IO.println s!"line {repr (← s.getLine)}" catch e => IO.println s!"{e}"
  show' "after a line"
  r.modify fun b => { b with pos }
  IO.println s!"read {(← s.read 3).toList}"
  show' "after a read"
  r.modify fun b => { b with pos }
  s.putStr "xy"
  show' "after putStr"
  r.modify fun b => { b with pos }
  s.write "z".toUTF8
  show' "after write"
-- (a write past 2^64 ends the process, out of memory)
#eval (ns.filter (· < 2^64)).forM stream

-- the parsers' white space
open Std.Internal.Parsec.ByteArray in
#eval ns.map fun n => match ws { array := "ab  c ".toUTF8, idx := n } with
  | .success it _ => it.idx
  | .error it _ => it.idx + 1000
open Std.Internal.Parsec.ByteArray in
#eval ns.map fun n =>
  let it : ByteArray.Iterator := { array := "ab  c ".toUTF8, idx := n }
  (it.curr, it.hasNext, it.next.idx, it.pos, it.remainingBytes)

-- channels
def chan (c : Option Nat) : IO Unit := do
  let c ← Std.Channel.new (α := Nat) c
  let t ← c.send (2^64)
  let v ← IO.wait (← c.recv)
  IO.wait t
  IO.println s!"{v}"
#eval [none, some 0, some 1, some 100].forM chan
