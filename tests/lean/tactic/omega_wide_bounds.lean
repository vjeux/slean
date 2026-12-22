/-! spec 001 FR2: omega's elimination run natively over integers past `i64` (a `UInt64` bound,
`2^64`), and by the port past `i128`, gives Lean's proofs and messages. -/

example (x y : Int) (h1 : 0 ≤ x ∧ x < 18446744073709551616) (h2 : y = x + 1) (h3 : y ≤ 0) :
    False := by
  omega

example (x y z : Int) (h1 : x < 2^64) (h2 : 2^64 ≤ y) (h3 : y ≤ x + z) (h4 : z ≤ 0) : False := by
  omega

-- Fourier-Motzkin over several variables, wide bounds combined, beside unrelated facts.
example (a b c d e : Int) (h1 : a ≥ 18446744073709551615) (h2 : b ≥ a + 18446744073709551616)
    (h3 : c ≥ b + 3) (h4 : c ≤ 36893488147419103233) (_h5 : d + e ≤ 7)
    (_h6 : d - 2 * e ≥ 18446744073709551616) : False := by
  omega

example (x y : Nat) (h1 : x < 2^64) (h2 : y < 2^64) (h3 : x + y ≥ 2^65) : False := by
  omega

-- Past `i128`: the port's run.
example (x : Int) (h1 : x ≥ 2^130) (h2 : x ≤ 2^130 - 1) : False := by
  omega

-- A failure, its counterexample printed.
example (x : Int) (h : x < 18446744073709551616) : x < 5 := by
  omega
