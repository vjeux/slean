/-!
What Lean's own compiled functions give for a `BitVec w` whose number has more than `w` bits, which `⟨300, sorry⟩ : BitVec 8`, an axiom or `unsafe` code can
make, and for one that `unsafe` code made of an integer below zero or of an object around a small number (`any_bits_are_as_in_stock_lean`, slean-init): a
line for each of the numbers below, with its results.
-/

unsafe def vector (w n : Nat) : BitVec w := unsafeCast n
/-- `-n` where a natural number is asked for. -/
unsafe def below (n : Nat) : Nat := unsafeCast (-(n : Int))
/-- `n`, an object for every `n` from 2 ^ 31 on. -/
unsafe def object (n : Nat) : Nat := unsafeCast (n : Int)
/-- The number, and what an integer of the same words is: that has the sign, and another value where a small number is no object. -/
unsafe def shown (n : Nat) : String := s!"{n}/{(unsafeCast n : Int)}"

def widths : List Nat := [0, 1, 7, 8, 63, 64, 65, 100, 128, 130, 200]

unsafe def numbers (w : Nat) : List Nat :=
  [0, 1, 2 ^ (w - 1), 2 ^ w - 1, 2 ^ w, 2 ^ w + 1, 2 ^ (w + 1) - 1, 2 ^ (w + 70) + 2 ^ w - 1, 300, 0x9e3779b97f4a7c15 ^ 5, below (2 ^ 31 + 5),
   below (2 ^ 64 + 1), below (2 ^ (w + 64) + 3), object (2 ^ 31 + 5), object (2 ^ 40)]

def counts (w : Nat) : List Nat := [0, 1, w - 1, w, w + 3, 64, 65, 200]

unsafe def main : IO Unit := do
  for w in widths do
    for n in numbers w do
      let x := vector w n
      IO.println s!"{w} {shown n}: {shown (-x).toNat} {shown (~~~x).toNat} {shown x.reverse.toNat} {shown x.clz.toNat} {shown x.ctz.toNat} \
        {shown x.cpop.toNat} {x.toInt} {x.msb} {x.hash} {shown (BitVec.ofNat w n).toNat} {shown (BitVec.ofInt w n).toNat} \
        {shown (BitVec.ofInt w (-n)).toNat}"
      IO.println s!"{w} {shown n} at {w}: {n.testBit w} {n.testBit 64} {n.testBit 1} {shown n.sqrt} {shown n.nextPowerOfTwo} {n.log2}"
      for b in [0, 2, 3, 7, 10, 16, 36] do
        IO.println s!"{w} {shown n} in {b}: {String.ofList (Nat.toDigits b n)}"
      for k in counts w do
        IO.println s!"{w} {shown n} by {k}: {shown (x <<< k).toNat} {shown (x.sshiftRight k).toNat} {shown (x.rotateLeft k).toNat} \
          {shown (x.rotateRight k).toNat} {shown (x.signExtend k).toNat} {shown (x.extractLsb' k 7).toNat} {shown (x.extractLsb' k 70).toNat} \
          {(n : Int) <<< k} {(n : Int) >>> k} {(-(n : Int)) <<< k} {(-(n : Int)) >>> k}"
      for m in numbers w do
        let y := vector w m
        IO.println s!"{w} {shown n} and {shown m}: {shown (x + y).toNat} {shown (x - y).toNat} {shown (x * y).toNat} {shown (x ++ y).toNat} \
          {x.slt y} {x.sle y}"
