import Lean
open Lean Meta

/-! spec 027 FR10: `evalNat` of an application without metavariables is memoized by object. Against
Lean: a closed sum whose subterms are shared, evaluated again and again (the memo's hits); an
exponent the threshold refuses, in two commands and twice in one (each refusal warns: an evaluation
that checks an exponent is never memoized), then accepted under a higher threshold; and a term
whose value appears once a metavariable in it is assigned (never memoized). -/

/-- `a + b` on `Nat`, as elaboration writes it. -/
def add (a b : Expr) : Expr := mkNatAdd a b

#eval show MetaM Unit from do
  let three := mkNatLit 3
  let s := add (add three three) (add three three)
  let t := add s (add s s)
  for _ in [0:3] do
    IO.println s!"{← (evalNat t).run}"
  IO.println s!"{← (evalNat (mkNatMul t (add t t))).run}"
  let x ← mkFreshExprMVar (mkConst ``Nat)
  IO.println s!"{← (evalNat (add t x)).run}"

def p300 : Nat := 2 ^ 300 + 1

/-- The value of the definition `n`, as elaboration wrote it. -/
def valueOf (n : Name) : MetaM Expr := return (← getConstInfo n).value!

#eval show MetaM Unit from do
  let e ← valueOf ``p300
  IO.println s!"{← (evalNat e).run}"
  IO.println s!"{← (evalNat e).run}"

#eval show MetaM Unit from do
  IO.println s!"{← (evalNat (← valueOf ``p300)).run}"

set_option exponentiation.threshold 400 in
#eval show MetaM Unit from do
  IO.println s!"{← (evalNat (← valueOf ``p300)).run}"

#eval show MetaM Unit from do
  IO.println s!"{← (evalNat (← valueOf ``p300)).run}"

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let e := add (add m (mkNatLit 1)) (mkNatLit 2)
  IO.println s!"{← (evalNat e).run}"
  m.mvarId!.assign (mkNatLit 4)
  IO.println s!"{← (evalNat e).run}"

/-- Every head `evalNat` has an alternative for, as elaboration writes it. -/
def forms : List Nat := [3 + 4, 9 - 2, 3 * 4, 9 / 2, 9 % 4, 2 ^ 5, Nat.succ 3, Nat.add 3 4,
  Nat.sub 9 2, Nat.mul 3 4, Nat.div 9 2, Nat.mod 9 4, Nat.pow 2 5, Add.add 3 4, Sub.sub 9 2,
  Mul.mul 3 4, Div.div 9 2, Mod.mod 9 4, Pow.pow 2 5, NatPow.pow 2 5, HAdd.hAdd 3 4, 0 + 0]

/-- The elements of a list literal's value. -/
partial def elems (e : Expr) : List Expr :=
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, as]) => a :: elems as
  | _ => []

#eval show MetaM Unit from do
  let es := elems (← valueOf ``forms)
  for _ in [0:2] do
    let mut vs := #[]
    for e in es do
      vs := vs.push (← (evalNat e).run)
    IO.println s!"{vs}"

example (n : Nat) : (n + 3 + 3) + (n + 3 + 3) + 0 = (n + 6) + (n + 6) := rfl
example : (3 + 3) * (3 + 3) + (3 + 3) = 42 := rfl
example : 2 ^ 300 = 2 ^ 300 + 0 := rfl
