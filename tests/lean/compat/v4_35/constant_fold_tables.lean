/-!
spec 036 FR4/FR5 Layer 2 (v4.33 to v4.35): LCNF constant folding uses those versions' folder tables
(`Lean/Compiler/LCNF/Simp/ConstantFold.lean` before v4.36: no `mod`, `neg`, `complement`, `sameArg`,
`idempotent`, shift or division annihilators, `Nat.beq`/`ble`/`blt`/`testBit` or hash and char folders;
`USize` results agreeing when the 32-bit one widened equals the 64-bit one; a `Char` literal only as
`Char.ofNat n`). The saved base declarations are byte-identical against stock v4.35.0; before the
fix slean folded with v4.36's tables (e.g. `24 % 5`, `x - x`, `x ^ 0`).
(The definitions are those of crates/slean-compiler/tests/diff/ConstantFoldTable.lean.)
-/

set_option trace.Compiler.saveBase true

def natArith (x : Nat) : Nat :=
  (3 + 4) * (10 - 3) / 2 % 5 + x * 1 + 0 + x * 0 + 2 ^ 10 + x / 8 + Nat.succ 4 + (0 - x) + x % 1 + (x - x) + 1 ^ x + x ^ 1 + x ^ 0
def natBits (x : Nat) : Nat :=
  ((12 &&& 10) ||| (5 ^^^ 3)) + (1 <<< 4) + (256 >>> 2) + (x &&& 0) + (x ||| 0) + (x ^^^ x) + (x &&& x) + (x ||| x) + Nat.log2 1024 + Nat.nextPowerOfTwo 100 + (x <<< 0) + (0 >>> x)
def natCmp (x : Nat) : Bool :=
  (3 == 4) || (decide (2 ≤ 5) && Nat.blt x 0) || Nat.ble 0 x || Nat.testBit 5 0 || decide (3 < 4) || decide (x = x) || Nat.testBit 0 x
def u8 (x : UInt8) : UInt8 :=
  ((200 : UInt8) + (100 : UInt8)) * (3 : UInt8) - (7 : UInt8) + x * (1 : UInt8) + x * (0 : UInt8) + x / (4 : UInt8) + x * (8 : UInt8) + ((255 : UInt8) &&& x) + ((0 : UInt8) ||| x) + (x ^^^ x) + ~~~(5 : UInt8) + (-(3 : UInt8)) + x % (1 : UInt8) + (x <<< (0 : UInt8)) + ((0 : UInt8) >>> x) + (x - x) + x / (1 : UInt8) + (0 : UInt8) / x + x % (0 : UInt8) + (x &&& x) + (x ||| (255 : UInt8)) + ((12 : UInt8) &&& (10 : UInt8)) + ((1 : UInt8) <<< (9 : UInt8))
def u16 (x : UInt16) : UInt16 :=
  ((60000 : UInt16) + (10000 : UInt16)) * (3 : UInt16) - (7 : UInt16) + x * (1 : UInt16) + x * (0 : UInt16) + x / (64 : UInt16) + x * (2 : UInt16) + (x &&& (0 : UInt16)) + (x ||| (0 : UInt16)) + (x ^^^ x) + ~~~(5 : UInt16) + (-(3 : UInt16)) + ((1 : UInt16) <<< (20 : UInt16)) + ((40000 : UInt16) >>> (3 : UInt16)) + ((5 : UInt16) ^^^ (3 : UInt16))
def u32 (x : UInt32) : UInt32 :=
  ((4000000000 : UInt32) + (400000000 : UInt32)) * (3 : UInt32) - (7 : UInt32) + x * (1 : UInt32) + x * (0 : UInt32) + x / (1024 : UInt32) + (8 : UInt32) * x + (x &&& (0 : UInt32)) + (x ||| (0 : UInt32)) + (x ^^^ x) + ~~~(5 : UInt32) + (-(3 : UInt32)) + (17 : UInt32) % (5 : UInt32) + (100 : UInt32) / (7 : UInt32) + ((7 : UInt32) ||| (8 : UInt32))
def u64 (x : UInt64) : UInt64 :=
  ((18000000000000000000 : UInt64) + (1000000000000000000 : UInt64)) * (3 : UInt64) - (7 : UInt64) + x * (1 : UInt64) + x * (0 : UInt64) + x / (4096 : UInt64) + x * (16 : UInt64) + (x &&& (0 : UInt64)) + (x ||| (0 : UInt64)) + (x ^^^ x) + ~~~(5 : UInt64) + (-(3 : UInt64)) + ((1 : UInt64) <<< (63 : UInt64)) + (12345 : UInt64) % (0 : UInt64) + ((1 : UInt64) <<< (65 : UInt64))
def usz (x : USize) : USize :=
  ((3 : USize) + (4 : USize)) * (2 : USize) - (1 : USize) + x * (1 : USize) + x * (0 : USize) + x / (16 : USize) + x * (4 : USize) + (4 : USize) * x + (x &&& (0 : USize)) + (x ||| (0 : USize)) + (x ^^^ x) + x % (1 : USize) + (x - x) + x / (1 : USize) + (0 : USize) / x + (5000000000 : USize) * (2 : USize) + (-(1 : USize)) + ((1 : USize) <<< (3 : USize)) + ((64 : USize) >>> (2 : USize)) + (x &&& x) + (x ||| (0 : USize)) + ((6 : USize) ^^^ (3 : USize))
def conv (x : Nat) : UInt64 :=
  (300 : Nat).toUInt8.toUInt64 + (UInt8.ofNat 300).toUInt64 + (70000 : UInt32).toUInt16.toUInt64 + (5 : UInt64).toUInt8.toUInt64 + x.toUInt64 + true.toUInt64 + (UInt32.ofNatClamp 5000000000).toUInt64 + (UInt8.ofNatClamp 7).toUInt64 + (1000 : UInt16).toUInt8.toUInt64 + (3 : UInt8).toUInt16.toUInt64 + (false.toUInt8).toUInt64
def usizeConv : Nat :=
  (5 : USize).toNat + (7 : UInt8).toUSize.toNat + (USize.ofNat 9).toUInt32.toNat + (5000000000 : USize).toNat + (USize.ofNatClamp 12).toNat + (3 : USize).toUInt8.toNat + (4 : USize).toUInt64.toNat + (9 : UInt64).toUSize.toNat
def strs : String :=
  "ab" ++ "cd" ++ "" ++ ("x".push 'y') ++ toString "abc".length ++ toString "héllo".utf8ByteSize ++ toString (12345 : Nat) ++ toString (Nat.reprFast 678)
def hashes : UInt64 := "abc".hash + mixHash 1 2
def chars : Nat := 'a'.utf8Size + (Char.ofNat 955).utf8Size + (Char.ofNat 1114112).toNat + 'z'.toNat
def task : Nat := (Task.pure 5).get
def arr : Array Nat := #[1, 2, 3]
def arrS (s : String) : Array String := #[s, s ++ "x", "lit"]
def decs (x : UInt32) : Bool :=
  decide ((3 : UInt32) < 4) && (5 : UInt64) == 5 && decide (x ≤ x) && decide ((7 : USize) < 8) && decide ((3 : UInt8) ≤ 2) && ("a" == "a") && (true == false) && decide ((9 : UInt16) = 9) && decide ((5000000000 : USize) < 6000000000)
def bools (b : Bool) : Nat := b.toNat + true.toNat + (if 3 < 4 then 1 else 0)
