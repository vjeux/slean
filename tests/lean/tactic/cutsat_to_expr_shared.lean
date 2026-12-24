import Lean
/-!
spec 002 FR27: a port shares the values its compiled code computes once. The Lean compiler's CSE
computes cutsat's `toExpr k` once in `mkDivEqProof`/`mkModEqProof` (the `var_eq` step and the
`div_eq`/`mod_eq` step over it), and the quotient's or remainder's `toExpr` once for
`div_eq'`/`mod_eq'` and `of_var_eq` (likewise `mkPowEqProof`'s `toExpr k`). The port built each
occurrence separately. The `.olean` writer merges equal terms, but not equal big numbers held by
distinct objects, so the two copies of `2^64` (`USize.size`) in Batteries' `Array.scanlMFast` bound
(this `grind only` call) wrote a different `.olean.private`. This file counts, per proof, the
distinct big-number objects its literals hold and the literal nodes over them. (The hypotheses have the number itself, not
`2 ^ 64`: `simp` makes the same number of that once more, and whether that one is the hypothesis's object isn't cutsat's doing.)
-/
open Lean

theorem scanl_stop_bound (as : Array Nat) (stop : Nat) :
    (USize.ofNat (min stop as.size)).toNat ≤ as.size := by
  grind only [USize.size_eq, USize.ofNat_eq_iff_mod_eq_toNat, = Nat.min_def]

theorem mod_bound (x : Nat) (h : x < 18446744073709551616) (y : Nat) (hy : y = x % 18446744073709551616) :
    y = x := by
  grind only

theorem div_bound (x : Nat) (h : x < 18446744073709551616) (y : Nat) (hy : y = x / 18446744073709551616) :
    y = 0 := by
  grind only

theorem pow_bound (x : Int) (h : x = 2) (y : Int) (hy : y = x ^ 64) :
    y = 18446744073709551616 := by
  grind only

-- The distinct objects of the big numbers (`2^63` and up) in a term's literals, and of those
-- literal nodes.
unsafe def bigNumObjects (e : Expr) : IO (Nat × Nat) := do
  let mut seen : Std.HashSet USize := {}
  let mut nums : Std.HashSet USize := {}
  let mut lits : Std.HashSet USize := {}
  let mut todo := #[e]
  while todo.size > 0 do
    let x := todo.back!
    todo := todo.pop
    let p := ptrAddrUnsafe x
    if seen.contains p then continue
    seen := seen.insert p
    match x with
    | .lit (.natVal n) =>
      if n ≥ 2 ^ 63 then
        nums := nums.insert (ptrAddrUnsafe n)
        lits := lits.insert p
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return (nums.size, lits.size)

-- Each proof's auxiliary lemma (the `grind` call's `_proof_1_1`).
#eval show MetaM Unit from do
  for n in [``scanl_stop_bound._proof_1_1, ``mod_bound._proof_1_1, ``div_bound._proof_1_1,
      ``pow_bound._proof_1_1] do
    let some (.thmInfo t) := (← getEnv).find? n | throwError "missing {n}"
    IO.println s!"{n}: {← unsafe bigNumObjects t.value}"
