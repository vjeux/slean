/-!
spec 023 FR69 (exact output): LCNF's simplifier on a `casesOn` of a `Nat` literal of 2^64 or more
(a curve order: `ZMod p`'s `val` cases on `p`). Matching the literal against `k + 1` binds `k` to
the literal minus one, as a `Nat`; slean's port bound it to 2^64 - 1 for every literal that does
not fit 64 bits, so `pred2 big` computed 2^64 - 2 and every such declaration shared one wrong
constant (corpus: EthLib's AltBn128/Secp256k1/Secp256r1 orders). The compiled declarations'
LCNF and their values must equal Lean's.
-/

def big : Nat := 21888242871839275222246405745257275088696311106579211948522263981627000123

@[inline] def zv (n : Nat) (x : Nat) : Nat := match n with
  | 0 => x
  | k + 1 => x % (k + 1) + k

@[inline] def pred2 (n : Nat) : Nat := match n with
  | 0 => 0
  | 1 => 1
  | k + 2 => k

set_option trace.Compiler.result true in
def use1 (x : Nat) : Nat := zv 21888242871839275222246405745257275088696311106579211948522263981627000123 x

set_option trace.Compiler.result true in
def use3 (x : Nat) : Nat := zv 18446744073709551616 x

def use4 (x : Nat) : Nat := zv 18446744073709551615 x
def use5 (x : Nat) : Nat := zv 340282366920938463463374607431768211456 x

set_option trace.Compiler.result true in
def use6 : Nat := pred2 21888242871839275222246405745257275088696311106579211948522263981627000123

def ZM : Nat → Type
  | 0 => Int
  | n + 1 => Fin (n + 1)

@[inline] def ZM.val : {n : Nat} → ZM n → Nat
  | 0, x => Int.natAbs x
  | _ + 1, x => Fin.val x

def pc (y : ZM 21888242871839275222246405745257275088696311106579211948522263981627000123) : Bool :=
  decide (y.val % 2 = 1)

#eval use1 5
#eval use3 5
#eval use4 5
#eval use5 5
#eval use6
#eval use6 == big - 2
#eval pc (⟨3, by decide⟩ : Fin _)
