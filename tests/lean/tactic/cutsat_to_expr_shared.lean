import Lean
/-!
spec 002 FR27: a port shares the values its compiled code computes once. The Lean compiler's CSE
computes cutsat's `toExpr k` once in `mkDivEqProof`/`mkModEqProof` (the `var_eq` step and the
`div_eq`/`mod_eq` step over it), and the quotient's or remainder's `toExpr` once for
`div_eq'`/`mod_eq'` and `of_var_eq` (likewise `mkPowEqProof`'s `toExpr k`). The port built each
occurrence separately, so the proof term held two equal copies where the reference holds one
object: Batteries' `Array.scanlMFast` (this `grind only` call, whose `USize.size` is `2^64`) wrote a
different `.olean.private`. `Expr.numObjs` counts distinct objects, so it sees the sharing.
-/
open Lean

theorem scanl_stop_bound (as : Array Nat) (stop : Nat) :
    (USize.ofNat (min stop as.size)).toNat ≤ as.size := by
  grind only [USize.size_eq, USize.ofNat_eq_iff_mod_eq_toNat, = Nat.min_def]

theorem mod_bound (x : Nat) (h : x < 2 ^ 64) (y : Nat) (hy : y = x % 18446744073709551616) :
    y = x := by
  grind only

theorem div_bound (x : Nat) (h : x < 2 ^ 64) (y : Nat) (hy : y = x / 18446744073709551616) :
    y = 0 := by
  grind only

theorem pow_bound (x : Int) (h : x = 2) (y : Int) (hy : y = x ^ 64) :
    y = 18446744073709551616 := by
  grind only

-- The distinct objects of this file's theorems' proofs (the auxiliary `_proof_N` lemmas the
-- `grind` calls make included), by name.
#eval show MetaM _ from do
  let ns := (← getEnv).constants.map₂.toList.filterMap fun (n, c) =>
    match c with | .thmInfo t => some (n, t.value) | _ => none
  let mut r := #[]
  for (n, v) in ns.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    r := r.push (n, ← v.numObjs)
  return r
