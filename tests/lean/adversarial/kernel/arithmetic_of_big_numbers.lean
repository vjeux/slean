import Lean
/-! Products, quotients, remainders and powers of big numbers in the kernel, in `Meta` and in compiled code (spec 014
FR92, spec 010 FR2), as stock Lean's, which computes them with GMP: at and around the lengths where slean's arithmetic
takes another algorithm (28, 56, 110 and 3,000 words), for numbers of like and of unlike lengths, with long runs of
zeros and of ones, and for quotients that are as long as the divisor, shorter, and exact. -/
open Lean Meta

/-- `n` words of a xorshift generator as one number, and the generator after them. -/
partial def number (s : UInt64) (n : Nat) : Nat × UInt64 :=
  if n ≤ 1 then
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 7)
    let s := s ^^^ (s <<< 17)
    (s.toNat, s)
  else
    let (a, s) := number s (n / 2)
    let (b, s) := number s (n - n / 2)
    (a + b * 2 ^ (64 * (n / 2)), s)

/-- What tells two long numbers apart, short enough to print. -/
def short (n : Nat) : String := s!"{n.log2 + 1} bits, {n % (2 ^ 61 - 1)}"

/-- The kernel's, `Meta`'s and compiled code's value of an operation, one of them when they agree. -/
def show3 (op : Name) (a b : Nat) (value : Nat) : MetaM String := do
  let e := mkApp2 (mkConst op) (mkRawNatLit a) (mkRawNatLit b)
  let word : Expr → String
    | .lit (.natVal g) => short g
    | _ => "no literal"
  let kernel := match Kernel.whnf (← getEnv) {} e with
    | .ok v => word v
    | .error _ => "error"
  let (inMeta, compiled) := (word (← whnf e), short value)
  if kernel == compiled && inMeta == compiled then return compiled
  return s!"kernel {kernel}; Meta {inMeta}; compiled {compiled}"

set_option exponentiation.threshold 40000 in
run_meta do
  let mut s : UInt64 := 0x243f6a8885a308d3
  for n in [1, 2, 3, 5, 8, 27, 28, 29, 55, 56, 57, 84, 109, 110, 111, 165, 220, 331, 512, 694, 1000, 2999, 3000, 3001, 4100, 9000] do
    let mut line := s!"{n} words"
    for m in [n, n - n / 9, n / 2 + 1, n / 3 + 1] do
      let (a, s₁) := number s n
      let (b, s₂) := number s₁ m
      let (r, s₃) := number s₂ (m - 1)
      s := s₃
      -- a random number, one with its low half zeros, and one that is all ones
      for a in [a, a / 2 ^ (32 * n) * 2 ^ (32 * n), 2 ^ (64 * n) - 1] do
        let p := a * b
        line := line ++ s!"\n  · {← show3 ``Nat.mul a b p}"
        line := line ++ s!"\n  / {← show3 ``Nat.div (p + r) b ((p + r) / b)}, {(p + r) / b == a + r / b}"
        line := line ++ s!"\n  % {← show3 ``Nat.mod (p + r) b ((p + r) % b)}, {(p + r) % b == r % b}"
        line := line ++ s!"\n  / {← show3 ``Nat.div p a (p / a)}, {p % a}"
        line := line ++ s!"\n  / {← show3 ``Nat.div a b (a / b)}; {← show3 ``Nat.mod a b (a % b)}"
      line := line ++ s!"\n  ·· {← show3 ``Nat.mul a a (a * a)}"
    IO.println line
  for (b, e) in [(3, 40000), (10, 9999), (2 ^ 64 - 1, 700), (12345678901234567891, 1023), (2 ^ 200 * 7, 257)] do
    IO.println s!"{b} ^ {e}: {← show3 ``Nat.pow b e (b ^ e)}"

theorem right : (2 ^ 30000 - 1) * (2 ^ 30000 + 1) = 2 ^ 60000 - 1 := by decide +kernel
theorem back : (3 ^ 50000 * 5 ^ 20000 + 7) / 5 ^ 20000 = 3 ^ 50000 ∧ (3 ^ 50000 * 5 ^ 20000 + 7) % 3 ^ 50000 = 7 := by
  decide +kernel
/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide ((3 ^ 50000 * 5 ^ 20000 + 7) % 3 ^ 50000 = 8) = true →
    decide ((3 ^ 50000 * 5 ^ 20000 + 7) % 3 ^ 50000 = 8) = true
-/
#guard_msgs in
theorem wrong : (3 ^ 50000 * 5 ^ 20000 + 7) % 3 ^ 50000 = 8 := by decide +kernel
