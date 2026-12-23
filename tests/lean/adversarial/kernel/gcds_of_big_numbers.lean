import Lean
/-! `Nat.gcd` of big numbers in the kernel, in `Meta` and in compiled code (spec 014 FR92): a short number and a long
one, two long ones, with a common factor and without. Many proofs by `decide +kernel` find primes so, by one `gcd` with
a factorial for each. Where its time grew with the square of the bits, 23 of 403 proofs of Left to Solve never ended,
and this file took minutes. -/
open Lean Meta

theorem short_and_long : (List.range 3000).all (fun i =>
    Nat.gcd (1000003 + i) (3 ^ 100000) == Nat.gcd (1000003 + i) (3 ^ 20)) = true := by decide +kernel
theorem long_and_short : (List.range 3000).all (fun i =>
    Nat.gcd (3 ^ 100000) (1000003 + i) == Nat.gcd (3 ^ 20) (1000003 + i)) = true := by decide +kernel
theorem two_long : Nat.gcd (2 ^ 2 ^ 18 - 1) (3 ^ 2 ^ 18 - 1) = 5 * 17 * 257 * 65537 := by decide +kernel
theorem with_zero : Nat.gcd 0 (3 ^ 100000) = 3 ^ 100000 ∧ Nat.gcd (3 ^ 100000) 0 = 3 ^ 100000 := by decide +kernel
theorem of_a_multiple : Nat.gcd (7 ^ 40000) (7 ^ 39999 * 5) = 7 ^ 39999 := by decide +kernel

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

run_meta do
  let mut s : UInt64 := 0x9e3779b97f4a7c15
  for (n, m, c) in [(1, 1, 0), (2, 1, 1), (2, 2, 0), (3, 2, 1), (40, 39, 5), (300, 300, 0), (300, 2, 299), (2000, 1000, 1),
      (4999, 4999, 3), (5000, 5000, 0), (5003, 5001, 60), (7000, 5500, 2000), (9000, 9000, 1), (12000, 11990, 4000)] do
    let (a, s₁) := number s n
    let (b, s₂) := number s₁ m
    let (c, s₃) := if c == 0 then (1, s₂) else number s₂ c
    s := s₃
    let (a, b) := (a * c, b * c)
    let e := mkApp2 (mkConst ``Nat.gcd) (mkRawNatLit a) (mkRawNatLit b)
    let value : Expr → String
      | .lit (.natVal g) => short g
      | _ => "no literal"
    let kernel := match Kernel.whnf (← getEnv) {} e with
      | .ok v => value v
      | .error _ => "error"
    IO.println s!"{n} and {m} words: kernel {kernel}; Meta {value (← whnf e)}; compiled {short (Nat.gcd a b)}"
    let g := Nat.gcd a b
    -- The kernel's verdict on the right value and on two wrong ones.
    let verdict (g : Nat) : MetaM String := do
      let nat := mkConst ``Nat
      let value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit g)
      let decl := .thmDecl { name := `X, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) nat e (mkRawNatLit g), value }
      return match (← getEnv).toKernelEnv.addDecl {} decl with
        | .ok _ => "accepted"
        | .error _ => "refused"
    IO.println s!"  {← verdict g}, {← verdict (g + 1)}, {← verdict (2 * g)}"
