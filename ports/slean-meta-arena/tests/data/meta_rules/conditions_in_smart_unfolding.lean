import Lean

/-!
From v4.37.0 on, smart unfolding reduces `&&`, `||`, `cond`, `ite` and `dite` by their condition
(`reduceSmartUnfoldingCond?` of src/Lean/Meta/WHNF.lean), so that a `match` in the argument they drop doesn't stop it
(GitHub #21). Before, it stopped there.
-/

open Lean Meta Elab Command Term

def fAnd : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n + 1 => !xs.isEmpty && match n with
    | 0 => true
    | m + 1 => fAnd xs m
def fOr : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n + 1 => xs.isEmpty || match n with
    | 0 => false
    | m + 1 => fOr xs m
def fCond : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n + 1 => bif xs.isEmpty then false else match n with
    | 0 => true
    | m + 1 => fCond xs m
def fIte : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n + 1 => if xs.isEmpty then false else match n with
    | 0 => true
    | m + 1 => fIte xs m
def fDIte : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n + 1 => if _ : xs.isEmpty then false else match n with
    | 0 => true
    | m + 1 => fDIte xs m

axiom k : Nat

/-- What `whnf` makes of `term`, and whether `rfl` proves that it is `value`. -/
def ask (what : String) (term value : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← instantiateMVars (← term)
  let value ← instantiateMVars (← value)
  let r ← whnf term
  IO.println s!"{what}: {if r == value then "the value" else if r == term then "stuck" else "something else"}, {
    ← isDefEq term value}"

#eval ask "&&" (do elabTerm (← `(fAnd [] (k + 1))) none) (do elabTerm (← `(false)) none)
#eval ask "||" (do elabTerm (← `(fOr [] (k + 1))) none) (do elabTerm (← `(true)) none)
#eval ask "cond" (do elabTerm (← `(fCond [] (k + 1))) none) (do elabTerm (← `(false)) none)
#eval ask "ite" (do elabTerm (← `(fIte [] (k + 1))) none) (do elabTerm (← `(false)) none)
#eval ask "dite" (do elabTerm (← `(fDIte [] (k + 1))) none) (do elabTerm (← `(false)) none)
#eval ask "&&, the match kept" (do elabTerm (← `(fAnd [1] (k + 1))) none) (do elabTerm (← `(false)) none)
#eval ask "&&, the match reduced" (do elabTerm (← `(fAnd [1] 1)) none) (do elabTerm (← `(true)) none)
