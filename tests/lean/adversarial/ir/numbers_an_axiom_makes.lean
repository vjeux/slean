/-!
Adversarial IR test (spec 006 FR16, spec 010 FR111): `Fin n`, `UInt8` to `UInt64`, `USize`, `Int8` to `Int64`, `ISize` and `BitVec w` made by an axiom
around a number too large for them (`⟨300, ax.elim⟩ : Fin 5`), as `sorry` or `unsafe` code can make them too. Every function on them answers as official
Lean's compiled one does, which the runtime's quick ways must not take for granted: for `BitVec` they have no answer there and Lean's own code runs.
-/

axiom ax : False
@[noinline] def mkFin (n v : Nat) : Fin n := ⟨v, ax.elim⟩
@[noinline] def mkBV (w v : Nat) : BitVec w := ⟨mkFin (2 ^ w) v⟩

def fins (n : Nat) (vs : List Nat) : IO Unit := do
  for v in vs do
    for u in vs do
      let (a, b) := (mkFin n v, mkFin n u)
      IO.println s!"Fin {n} {v} {u}: {(a + b).val} {(a - b).val} {(a * b).val} {(a / b).val} {(a % b).val} {(a &&& b).val} {(a ||| b).val} \
        {(a ^^^ b).val} {(a <<< mkFin n (u % 70)).val} {(a >>> b).val} {decide (a < b)} {decide (a ≤ b)} {decide (a = b)} {(compare a b).ctorIdx}"
    let a := mkFin n v
    IO.println s!"Fin {n} {v}: {a.val} {(-a).val} {(a.modn 7).val} {a.log2.val} {a.rev.val} {a} {repr a} {hash a} {a.toNat}"

def vectors (w : Nat) (vs : List Nat) : IO Unit := do
  for v in vs do
    let x := mkBV w v
    IO.println s!"BitVec {w} {v}: {x.toNat} {(-x).toNat} {(~~~x).toNat} {x.toInt} {x.msb} {hash x} {x.reverse.toNat} {x.clz.toNat} {x.ctz.toNat} \
      {x.cpop.toNat} {(x <<< 3).toNat} {(x >>> 3).toNat} {(x.sshiftRight 3).toNat} {(x.rotateLeft 3).toNat} {(x.rotateRight 3).toNat} \
      {(x.signExtend (w + 8)).toNat} {(x.setWidth (w + 8)).toNat} {(x.extractLsb' 1 9).toNat} {x.toHex} {x.getLsbD 3} {x.getMsbD 0}"
    for u in vs do
      let y := mkBV w u
      IO.println s!"BitVec {w} {v} {u}: {(x + y).toNat} {(x - y).toNat} {(x * y).toNat} {(x / y).toNat} {(x % y).toNat} {(x &&& y).toNat} \
        {(x ||| y).toNat} {(x ^^^ y).toNat} {(x ++ y).toNat} {x.slt y} {x.sle y} {x.ult y} {x.ule y} {x == y} {(BitVec.adc x y true).1} \
        {(BitVec.adc x y true).2.toNat} {(x.sdiv y).toNat} {(x.srem y).toNat} {(x.smod y).toNat}"

def words (vs : List Nat) : IO Unit := do
  for v in vs do
    let (b8, b64) := (mkBV 8 v, mkBV 64 v)
    let (x8, x16, x32, x64) := (UInt8.ofBitVec b8, UInt16.ofBitVec (mkBV 16 v), UInt32.ofBitVec (mkBV 32 v), UInt64.ofBitVec b64)
    IO.println s!"UInt {v}: {x8} {x16} {x32} {x64} {x8.toNat} {x64.toNat} {x8 + 1} {x64 * 3} {x8.toBitVec.toNat} {x64.toBitVec.toNat} {(x8 == 44)} {hash x64}"
    let (y8, y64) := (UInt8.ofFin (mkFin 256 v), UInt64.ofFin (mkFin (2 ^ 64) v))
    IO.println s!"UInt.ofFin {v}: {y8} {y64} {y8.toNat} {y64.toNat} {y8 / 3} {y64 % 7}"
    let (z8, z64) := (UInt8.ofNatLT v ax.elim, UInt64.ofNatLT v ax.elim)
    IO.println s!"UInt.ofNatLT {v}: {z8} {z64} {z8.toNat} {z64.toNat} {z8 >>> 1} {z64 <<< 1}"
    let (i8, i64) := (Int8.ofBitVec b8, Int64.ofBitVec b64)
    IO.println s!"Int {v}: {i8} {i64} {i8.toInt} {i64.toInt} {i8.toBitVec.toNat} {i64.toBitVec.toNat} {i8 + 1} {i64 * 3} {-i8} {i64 / 7} \
      {i8.toNatClampNeg} {decide (i8 < 0)} {hash i64}"
    let (u, s) := (USize.ofBitVec (mkBV System.Platform.numBits v), ISize.ofBitVec (mkBV System.Platform.numBits v))
    IO.println s!"Size {v}: {u} {s} {u.toNat} {s.toInt}"

def main : IO Unit := do
  let vs := [0, 1, 5, 255, 256, 300, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 300, 2 ^ 100 + 2 ^ 64 + 77]
  for n in [1, 5, 256, 2 ^ 64, 2 ^ 64 + 1] do
    fins n vs
  for w in [0, 1, 8, 64, 65, 100] do
    vectors w vs
  words vs
