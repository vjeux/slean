/-!
spec 023 FR69 (exact output): `Nat` literals of 2^64 or more (curve orders, 2^128, 2^255) through the
compiler's paths (constant folding, `casesOn` of a literal, closed-term extraction) and the
interpreter's: every value printed must equal Lean's. A port that converts such a literal to a
fixed-width integer with a saturating or default fallback (`to_u64().map_or(u64::MAX, …)`) computes
with a wrong constant; this file catches it by value.
-/

def p : Nat := 21888242871839275222246405745257275088696311106579211948522263981627000123
def q : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def n : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def two64 : Nat := 18446744073709551616

-- Constant folding of literals.
def c1 : Nat := p * q
def c2 : Nat := q % p
def c3 : Nat := q / p
def c4 : Nat := p + 1
def c5 : Nat := q - 1
def c6 : Nat := p - q
def c7 : Nat := p <<< 3
def c8 : Nat := q >>> 70
def c9 : Nat := p &&& q
def c10 : Nat := p ||| q
def c11 : Nat := p ^^^ q
def c12 : Nat := 2 ^ 255
def c13 : Nat := 2 ^ 256 - 1
def c14 : Bool := decide (p < q)
def c15 : Bool := decide (q ≤ p)
def c16 : Bool := p == q
def c17 : Bool := Nat.ble p q
def c18 : Bool := Nat.testBit q 200
def c19 : Nat := Nat.log2 q
def c20 : Nat := Nat.nextPowerOfTwo p
def c21 : UInt64 := p.toUInt64
def c22 : UInt8 := UInt8.ofNat q
def c23 : UInt32 := UInt32.ofNat two64
def c24 : Nat := Nat.pred p
def c25 : Nat := Nat.pred two64
def c26 : Nat := Nat.succ (Nat.succ p)
def c27 : USize := USize.ofNat (two64 + 5)
def c28 : Int := (p : Int) - (q : Int)
def c29 : Nat := (-(p : Int)).toNat + (p : Int).toNat
def c30 : Fin 7 := Fin.ofNat 7 p

-- Literals as discriminants (`casesOn` of a literal).
@[inline] def m1 (k : Nat) (x : Nat) : Nat := match k with
  | 0 => x
  | j + 1 => x % (j + 1) + j
@[inline] def m2 (k : Nat) : Nat := match k with
  | 0 => 0
  | 1 => 1
  | j + 2 => j
def d1 (x : Nat) : Nat := m1 p x
def d2 (x : Nat) : Nat := m1 two64 x
def d3 (x : Nat) : Nat := m1 (two64 - 1) x
def d4 (x : Nat) : Nat := m1 340282366920938463463374607431768211456 x
def d5 : Nat := m2 p
def d6 : Nat := m2 two64
def d7 (x : Nat) : Bool := match x with
  | 21888242871839275222246405745257275088696311106579211948522263981627000123 => true
  | _ => false

-- Functions over big literals (folding with a variable).
def f1 (x : Nat) : Nat := (x * p + q) % p
def f2 (x : Nat) : Nat := x * 2 ^ 200
def f3 (x : Nat) : Nat := x % 2 ^ 130
def f4 (x : Nat) : Nat := x / 2 ^ 100
def f5 (x : Nat) : Nat := if x < n then x + n else x - n
def f6 (x : Nat) : Nat := (2 ^ 256) * x
def f7 (x : Nat) : Nat := x * 340282366920938463463374607431768211456
def f8 (x : Nat) : Nat := x ^ 3 % p

#eval (c1, c2, c3, c4, c5, c6)
#eval (c7, c8, c9, c10, c11)
#eval (c12, c13, c14, c15, c16, c17, c18, c19, c20)
#eval (c21, c22, c23, c24, c25, c26, c27, c28, c29, c30)
#eval (d1 5, d2 5, d3 5, d4 5, d5, d6, d7 p, d7 q)
#eval (f1 3, f2 3, f3 (2 ^ 140 + 9), f4 (2 ^ 140 + 9), f5 7, f5 (n + 7), f6 3, f7 3, f8 12345)
#eval (d5 == p - 2, d6 == two64 - 2, d2 0 == two64 - 1)
