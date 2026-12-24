import Lean
open Lean Meta

/-! spec 014 FR88: two terms that end in one part are one without a look into what the part names: it may be a constant that
isn't there, or go down thousands of terms. -/

def nat := mkConst ``Nat
def fn := Expr.forallE `x nat nat .default

/-- `n` terms around `last`: sums, applications, or binders. -/
def around (kind : String) (n : Nat) (last : Expr) : Expr := Id.run do
  let mut e := if kind matches "sums" | "arguments" then last else last.liftLooseBVars 0 n
  for i in [:n] do
    e := match kind with
      | "sums" => mkApp2 (mkConst ``Nat.add) (mkNatLit i) e
      | "arguments" => mkApp e (mkNatLit i)
      | "functions" => .lam `x nat e .default
      | "types" => .forallE `x nat e .default
      | _ => .letE `x nat (mkNatLit 1) e false
  return e

def ask (what : String) (a b : Expr) : MetaM Unit := do
  let said := match Kernel.isDefEq (← getEnv) {} a b with
    | .ok r => s!"{r}"
    | .error .deepRecursion => "deep recursion"
    | .error .deterministicTimeout => "timeout"
    | .error (.unknownConstant _ n) => s!"no constant {n}"
    | .error (.other m) => m
    | .error e => s!"another error ({e.ctorIdx})"
  IO.println s!"{what}: {said}"

/-- `fun x => x e`, whose binder has the name `n`. -/
def under (n : Name) (e : Expr) : Expr := .lam n fn (mkApp (.bvar 0) e) .default

/-- What nobody can look up or work out. -/
def odd : List (String × Expr) := [
  ("a constant that isn't there", mkConst `gone),
  ("one with levels", mkConst `gone [1]),
  ("a level too many", mkConst ``Nat [1]),
  ("a part of nothing", .proj `gone 3 (mkNatLit 1)),
  ("a variable of nobody's", .bvar 7),
  ("a free one", .fvar ⟨`gone⟩),
  ("a hole", .mvar ⟨`gone⟩),
  ("a sort as a function", mkApp (.sort 0) (mkNatLit 1))]

set_option maxRecDepth 1000000 in
run_meta do
  for (what, e) in odd do
    ask what e e
    ask s!"{what}, another binder's name" (under `x e) (under `y e)
    ask s!"{what}, in a sum" (under `x (around "sums" 10 e)) (under `y (around "sums" 10 e))
  for kind in ["sums", "arguments", "functions", "types", "lets"] do
    for n in [10, 3000, 30000] do
      -- `(fun a x => x …a…) 5` and `fun x => x …5…`: the part in two closures, of which one reads a variable there
      let t := around kind n
      let f := .lam `a nat (under `x (t (.bvar 1))) .default
      ask s!"{n} {kind}, a variable for the last" (mkApp f (mkNatLit 5)) (under `x (t (mkNatLit 5)))
      ask s!"{n} {kind}, another number" (mkApp f (mkNatLit 5)) (under `x (t (mkNatLit 6)))
      ask s!"{n} {kind}, a constant that isn't there" (mkApp f (mkConst `gone)) (under `x (t (mkConst `gone)))
      ask s!"{n} {kind}, the last binder's name" (under `x (t (under `y (mkConst `gone)))) (under `x (t (under `z (mkConst `gone))))
