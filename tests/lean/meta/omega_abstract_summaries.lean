import Lean
open Lean Meta

/-! spec 027 FR10: omega's case splits (`splitDisjunction`) abstract each case's hypothesis out of
the proof built under it (`mkLambdaFVars #[h] p`), and inside omega slean's abstraction of free
variables skips the subterms whose recorded free-variable summary shows none of the abstracted
variables. The proofs must be the terms Lean builds: each theorem below needs nested case splits
(disjunctive hypotheses, `%`, `/` and `≠`; `splits_or`'s proof is big enough to keep summaries),
and the hash of its proof term is printed. -/

theorem splits_or (a b c d e f g h : Nat) (ha : a < 2 ∨ a > 20) (hb : b < 2 ∨ b > 20)
    (hc : c < 2 ∨ c > 20) (hd : d < 2 ∨ d > 20) (he : e < 2 ∨ e > 20) (hf : f < 2 ∨ f > 20)
    (hg : g < 2 ∨ g > 20) (hh : h < 2 ∨ h > 20) : a + b + c + d + e + f + g + h ≠ 17 := by
  omega

theorem splits_mod (x y z : Nat) (hy : y % 3 = 1 ∨ y % 3 = 2) (hz : z % 4 = 1 ∨ z % 4 = 3)
    (h : (x + y) % 3 = 0) (h' : (x + z) % 4 = 2) : x % 3 ≠ y % 3 ∧ x % 4 = z % 4 := by
  omega

theorem splits_ne (a b c d : Int) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : a ≤ b + 1)
    (h5 : b ≤ c + 1) (h6 : c ≤ d + 1) (h7 : d ≤ a) : a < b ∨ b < c ∨ c < d ∨ a > d + 2 := by
  omega

theorem splits_minmax (a b c : Int) (h : max a b + min b c = 10) (h1 : a ≤ 3) (h2 : c ≤ 3)
    (h3 : 0 ≤ a) (h4 : 0 ≤ c) : b ≥ 4 := by
  omega

#eval show MetaM Unit from do
  for n in [``splits_or, ``splits_mod, ``splits_ne, ``splits_minmax] do
    let .thmInfo t ← getConstInfo n | throwError "{n}: not a theorem"
    IO.println s!"{n}: proof hash {hash t.value}"
