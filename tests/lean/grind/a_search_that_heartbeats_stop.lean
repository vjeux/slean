/-!
spec 027 FR81: for these integers `cutsat` searches for long, and official Lean stops it at the default limit of heartbeats, after 9 s. Up to 1.24.0 slean
counted about a fifth of Lean's heartbeats in this search: it came to its end below the limit, and then its proof ended the process, with 16 GB. The proof has
a `let` for each of 1,049,335 polynomials, and a term can't have more than 1,048,575 open variables, in Lean either (`too many bound variables`).
(With `maxHeartbeats` at 700,000 it's still so: slean counts 0.94 of Lean's here, and the search comes to its end just below that.)
-/
example (x y z : Int) : 101*x + 103*y ≤ 107*z → 107*z ≤ 101*x + 103*y + 1 → 97*x ≤ 89*y + 3 → 89*y ≤ 97*x + 2 → x ≥ 1 → x ≤ 50 → y ≠ x → z ≥ 5 → False := by
  fail_if_success grind
  sorry
