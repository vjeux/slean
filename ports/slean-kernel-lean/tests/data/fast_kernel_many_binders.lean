import Lean
open Lean

/-! A proposition under 30,000 `∀`s whose body names all their variables, taken for itself and for another
one: the kernel goes under them all once. -/
def binders (n : Nat) : CoreM Unit := do
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let add := mkApp2 (mkConst ``Nat.add)
  let all (more : Expr → Expr) := Id.run do
    let mut sum := zero
    for i in [0:n] do sum := add sum (.bvar i)
    let mut e := mkApp3 (mkConst ``Eq [1]) nat (more sum) zero
    for i in [0:n] do e := .forallE (.num `x i) nat e .default
    return e
  for (what, more) in [("the same", fun e => add e zero), ("another", fun e => add e (mkRawNatLit 1))] do
    let answer := match (← getEnv).addDeclCore 0 0 (.thmDecl {
        name := `X, levelParams := [], type := .forallE `h (all id) (all more) .default
        value := .lam `h (all id) (.bvar 0) .default }) none with
      | .ok _ => "accept"
      | .error (.declTypeMismatch ..) => "reject"
      | .error _ => "another error"
    IO.println s!"a proposition under {n} binders, {what}: {answer}"

#eval binders 40
#eval binders 30000
