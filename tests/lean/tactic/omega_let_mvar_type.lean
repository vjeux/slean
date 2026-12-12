/-!
spec 027 FR5: a monadic `match_expr` (a `do` element, `meta := true`) matches
`instantiateMVarsIfMVarApp` of its discriminant, nested `match_expr α with` included.
omega's `pushNot` matches `whnfR P` without instantiating it. When `P` is a tactic `let`
whose value is an elaborated relation, the relation's type argument is still an assigned
metavariable (`@LT.lt ?α _ r (2 ^ k)`), and Lean's `match_expr α with | Nat` sees `Nat` through
it. A structural check fell through to `_`: the negated `let` fact was dropped, and
omega failed on the second example. On the first example it built a different, still valid,
proof (found in lean-dojo/FloatLib's NativeWordProduct.finish_eq, an `.olean.private` diff).
-/

example (r k : Nat) : True := by
  let carry := r = 2 ^ (k + 1)
  have : ¬carry → r ≠ 2 ^ (k + 1) := by
    intro hc
    omega
  trivial

example (r k : Nat) : True := by
  let small := r < 2 ^ k
  have : ¬small → 2 ^ k ≤ r := by
    intro hs
    omega
  trivial

example (r k : Nat) : True := by
  let big := 2 ^ k ≤ r
  have : ¬big → r < 2 ^ k := by
    intro hb
    omega
  trivial

example (x y : Int) : True := by
  let lt := x < y
  have : ¬lt → y ≤ x := by
    intro h
    omega
  trivial

set_option trace.omega true in
example (r k x : Nat) : True := by
  let carry := r = 2 ^ (k + 1)
  have : (x = 1 ↔ carry) → r ≤ 2 ^ (k + 1) → 2 ^ (k + 1) ≤ r → x = 1 := by
    intro h h1 h2
    omega
  trivial
