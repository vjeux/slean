/-!
spec 010 FR87, FR111: a natural number that `unsafe` code made of an integer below zero, or of an object around a small one, goes through the functions
that the runtime computes in the place of Lean's own code with its sign, as in official Lean: `BitVec`'s, and the bits, the root and the digits of a `Nat`.
-/

unsafe def belowImpl (n : Nat) : Nat := unsafeCast (-(n : Int))
/-- `-n` where a natural number is asked for. -/
@[implemented_by belowImpl, noinline] opaque below (n : Nat) : Nat
unsafe def objectImpl (n : Nat) : Nat := unsafeCast (n : Int)
/-- `n`, an object for every `n` from 2 ^ 31 on. -/
@[implemented_by objectImpl, noinline] opaque object (n : Nat) : Nat
unsafe def signedImpl (n : Nat) : String := if ptrAddrUnsafe n % 2 == 1 then toString n else s!"{(unsafeCast n : Int)}b"
/-- The number with its sign, and `b` for an object. -/
@[implemented_by signedImpl, noinline] opaque signed (n : Nat) : String

axiom ax : False
@[noinline] def mkBV (w v : Nat) : BitVec w := ⟨⟨v, ax.elim⟩⟩

def numbers : List (String × Nat) :=
  [("0", 0), ("300", 300), ("2^64+7", 2 ^ 64 + 7), ("-(2^31+5)", below (2 ^ 31 + 5)), ("-(2^40+1)", below (2 ^ 40 + 1)), ("-2^63", below (2 ^ 63)),
   ("-2^64", below (2 ^ 64)), ("-(2^70+3)", below (2 ^ 70 + 3)), ("-(2^200+7)", below (2 ^ 200 + 7)), ("object 2^31+5", object (2 ^ 31 + 5)),
   ("object 2^40", object (2 ^ 40))]

def nats : IO Unit := do
  for (s, a) in numbers do
    IO.println s!"{s}: {[0, 1, 5, 40, 63, 64, 70, 71, 200, 300].map a.testBit} {signed a.sqrt} {signed a.nextPowerOfTwo} {a.log2} {a} {a.repr} \
      {[0, 1, 2, 3, 7, 10, 16, 36].map fun b => String.ofList (a.toDigits b)}"
    for (t, i) in numbers do
      -- (as the place of a bit; official Lean ends for some of them as a shift's)
      IO.println s!"{s} at {t}: {a.testBit i} {signed (a >>> i)}"

def vectors (w : Nat) : IO Unit := do
  for (s, v) in numbers do
    let x := mkBV w v
    let two : List (String × Nat) := [("ofNat", (BitVec.ofNat w v).toNat), ("neg", (-x).toNat), ("not", (~~~x).toNat), ("reverse", x.reverse.toNat),
      ("clz", x.clz.toNat), ("ctz", x.ctz.toNat), ("cpop", x.cpop.toNat), ("shl", (x <<< 3).toNat), ("shr", (x >>> 3).toNat),
      ("sshr", (x.sshiftRight 3).toNat), ("rotl", (x.rotateLeft 3).toNat), ("rotr", (x.rotateRight 3).toNat), ("sext", (x.signExtend (w + 8)).toNat),
      ("sext shorter", (x.signExtend (w - 1)).toNat), ("width", (x.setWidth (w + 8)).toNat), ("width shorter", (x.setWidth (w - 1)).toNat),
      ("extract", (x.extractLsb' 1 9).toNat), ("extract 40", (x.extractLsb' 40 100).toNat), ("abs", x.abs.toNat), ("concat", (x.concat true).toNat),
      ("cons", (x.cons true).toNat), ("replicate", (x.replicate 3).toNat)]
    IO.println s!"BitVec {w} {s}: {two.map fun (n, x) => (n, signed x)} {x.toInt} {x.msb} {hash x} {x.toHex} {x.getLsbD 3} {x.getMsbD 0} \
      {(BitVec.ofInt w x.toInt).toNat}"
    for (t, u) in numbers do
      let y := mkBV w u
      let two : List Nat := [(x + y).toNat, (x - y).toNat, (x * y).toNat, (x / y).toNat, (x % y).toNat, (x &&& y).toNat, (x ||| y).toNat,
        (x ^^^ y).toNat, (x ++ y).toNat, (BitVec.adc x y true).2.toNat, (x.sdiv y).toNat, (x.srem y).toNat, (x.smod y).toNat]
      IO.println s!"BitVec {w} {s} {t}: {two.map signed} {x.slt y} {x.sle y} {x.ult y} {x.ule y} {x == y} {(BitVec.adc x y true).1}"

def main : IO Unit := do
  nats
  for w in [0, 1, 8, 64, 65, 70, 130] do
    vectors w
