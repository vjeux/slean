import Lean

/-!
From v4.37.0 on, `simp +arith` (src/Lean/Meta/Tactic/Simp/Arith): proves by the theorems for the kernel's evaluation
(`_k`); takes a relation for one of `Nat` or `Int` by its type; reads a negated numeral as the number; and writes
`x + -1 * y = 0` as `x = y`. Before, it went by the relation's instance, read `-3` as the negation of 3, and left an
equation with 0 that was in normal form.
-/

open Lean Meta Elab Command Term

abbrev N := Nat
abbrev Z := Int
axiom a : Nat
axiom b : Nat
axiom m : N
axiom n : N
axiom i : Int
axiom j : Int
axiom k : Z
axiom l : Z

/-- What `simp +arith` makes of `term`, and the theorems its proof has. -/
def ask (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← term
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let ctx ← Simp.mkContext { arith := true } (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp term ctx
  let theorems := match r.proof? with
    | some proof => proof.getUsedConstants.filter fun (c : Name) =>
      c.getPrefix.toString ∈ ["Nat.Internal.Linear.Expr", "Nat.Internal.Linear.ExprCnstr", "Int.Internal.Linear",
        "Int.Internal.Linear.Expr"] && ["eq_", "norm_", "le_", "dvd_"].any (c.getString!.startsWith ·)
    | none => #[]
  let result ← if r.expr == term then pure "left as it is" else (toString ·) <$> ppExpr r.expr
  IO.println s!"{← ppExpr term}: {result}{if r.proof?.isSome then s!" by {theorems}" else ""}"

#eval ask (do elabTerm (← `(a + 1 ≤ b + a + 1)) none)
#eval ask (do elabTerm (← `(a + 2 + b + a = b + 1 + a)) none)
#eval ask (do elabTerm (← `(a + 2 + b + a)) none)
#eval ask (do elabTerm (← `(i + 1 ≤ j + i + 1)) none)
#eval ask (do elabTerm (← `((2 : Int) ∣ 4 * i + 6)) none)
#eval ask (do elabTerm (← `(i + -3 ≤ 0)) none)
#eval ask (do elabTerm (← `(i + -3 = j)) none)
#eval ask (do elabTerm (← `(i + -1 * j = 0)) none)
#eval ask (do elabTerm (← `(i + -3 = 0)) none)
#eval ask (do elabTerm (← `(2 * i + 2 * j = 0)) none)
#eval ask (do elabTerm (← `(2 * i + 2 * j = 1)) none)

/-- What the simprocs for `Nat`, `Int` and `∣` make of `term` when a program asks them. -/
def call (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← term
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let show' (r : Option (Expr × Expr)) : MetaM String := do
    let some (e, _) := r | return "nothing"
    return toString (← ppExpr e)
  IO.println s!"{← ppExpr term}: {← show' (← Simp.Arith.Nat.simpCnstr? term)}, {
    ← show' (← Simp.Arith.Int.simpRel? term)}, {← show' (← Simp.Arith.Int.simpDvd? term)}"

#eval call (do elabTerm (← `(a < a)) none)
#eval call (do elabTerm (← `(m < m)) none)
#eval call (do elabTerm (← `(m + 1 ≤ m)) none)
#eval call (do elabTerm (← `(m ≥ n + m)) none)
#eval call (do elabTerm (← `(m > n + m)) none)
#eval call (do elabTerm (← `(i < i)) none)
#eval call (do elabTerm (← `(k < k)) none)
#eval call (do elabTerm (← `(k + 1 ≤ k)) none)
#eval call (do elabTerm (← `(k ≥ l + k)) none)
#eval call (do elabTerm (← `(k > l + k)) none)
#eval call (do elabTerm (← `((2 : Int) ∣ 4 * i + 6)) none)
#eval call (do elabTerm (← `((2 : Z) ∣ 4 * k + 6)) none)
