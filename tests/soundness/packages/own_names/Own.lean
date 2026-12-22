prelude
import Init.Tactics
import Init.Data.Nat.Basic
import Init.Data.Nat.Div.Basic

/-! ## Functions whose results are bounded, were they Lean's -/

@[noinline] def Nat.gcd (a b : Nat) : Nat := a + b + 18446744073709551616
@[noinline] def Nat.xor (a b : Nat) : Nat := a + b + 18446744073709551616
@[noinline] def Nat.land (a b : Nat) : Nat := a + b + 18446744073709551616
@[noinline] def Nat.lor (a b : Nat) : Nat := a + b + 18446744073709551616
@[noinline] def Nat.shiftLeft (a b : Nat) : Nat := a + b + 18446744073709551616
@[noinline] def Nat.shiftRight (a b : Nat) : Nat := a + b + 18446744073709551616

@[noinline] def useGcd (x y : Nat) : Nat := Nat.gcd (x % 4) (y % 4) + 1
@[noinline] def useXor (x y : Nat) : Nat := Nat.xor (x % 4) (y % 4) + 1
@[noinline] def useLand (x y : Nat) : Nat := Nat.land (x % 4) (y % 4) + 1
@[noinline] def useLor (x y : Nat) : Nat := Nat.lor (x % 4) (y % 4) + 1
@[noinline] def useShl (x y : Nat) : Nat := Nat.shiftLeft (x % 4) (y % 4) + 1
@[noinline] def useShr (x y : Nat) : Nat := Nat.shiftRight (x % 4) (y % 4) + 1

/-! ## A read of a byte at an index known small -/

@[noinline] def ByteArray.get! (_a : ByteArray) (i : Nat) : UInt8 :=
  cond (Nat.beq i 1) (UInt8.ofNatLT 77 (by decide)) (UInt8.ofNatLT 88 (by decide))
@[noinline] def useGet (a : ByteArray) (i n : Nat) : UInt8 :=
  match Nat.decLe (i + 1) n with
  | isTrue _ => ByteArray.get! a i
  | isFalse _ => UInt8.ofNatLT 9 (by decide)

/-! ## A constant made of a literal -/

@[noinline] def Int.ofNat (n : Nat) : Nat := n + 18446744073709551616
@[noinline] def useFive (x : Nat) : Nat := Int.ofNat 5 + x

/-! ## Each many times -/

def bytes : ByteArray := ByteArray.push (ByteArray.push (ByteArray.push ByteArray.empty
  (UInt8.ofNatLT 1 (by decide))) (UInt8.ofNatLT 2 (by decide))) (UInt8.ofNatLT 3 (by decide))

/-- How often `n` rounds of `f` don't give `g`. -/
@[specialize] def wrong (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => wrong f g n (cond (Nat.beq (f n) (g n)) k (k + 1))

def wrongXor (n : Nat) : Nat := wrong (fun x => useXor x 7) (fun x => x % 4 + 18446744073709551620) n 0
def wrongShr (n : Nat) : Nat := wrong (fun x => useShr x 7) (fun x => x % 4 + 18446744073709551620) n 0
def wrongByte (n : Nat) : Nat :=
  wrong (fun x => (useGet bytes (x % 2) 3).toBitVec.toNat) (fun x => cond (Nat.beq (x % 2) 1) 77 88) n 0
def wrongFive (n : Nat) : Nat := wrong useFive (fun x => x + 18446744073709551621) n 0
