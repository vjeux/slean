/-!
spec 027 FR18: the terms `omega` builds without the application builder (`le_of_le_of_eq` for an
inequality, the congruence lemmas of a linear combination's sums, differences, products and
negations, and `of_decide_eq_true` for an impossible constraint and for `bmod`'s bound on the
coefficients' length) are the ones Lean's `mkAppM` and `mkDecideProof` build.
-/

theorem lin (a b c : Int) (h1 : a + 2 * b ≤ c) (h2 : -(b - c) < a) (h3 : 0 ≤ b) : False := by omega

theorem hard (x y : Int) (h : 3 * x + 5 * y = 1) (h2 : 0 ≤ x) (h3 : x ≤ 1) (h4 : 0 ≤ y)
    (h5 : y ≤ 1) : False := by omega

set_option pp.explicit true
set_option pp.proofs true
#print lin._proof_1_1
#print hard._proof_1_1
