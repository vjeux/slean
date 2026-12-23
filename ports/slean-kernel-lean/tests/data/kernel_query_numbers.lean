import Lean
open Lean

/-! `Nat` operations over a metavariable, or over a variable of no binder, that reducing takes away. Neither is
a free variable to Lean's kernel (`has_fvar`), which computes the numbers as in a closed term. -/

def answer (e : Except Kernel.Exception α) (f : α → MetaM String) : MetaM String := do
  let under (l : LocalContext) := s!"under {(l.foldl (fun ns d => ns.push d.userName) #[]).toList}"
  match e with
  | .ok a => f a
  | .error (.unknownConstant _ n) => return s!"unknown constant {n}"
  | .error (.funExpected _ l _) => return s!"no function {under l}"
  | .error (.other m) => return m
  | .error .deepRecursion => return "deep recursion"
  | .error _ => return "another error"

run_meta do
  let env ← getEnv
  let nat := mkConst ``Nat
  let n := mkRawNatLit
  let op (f : Name) (a b : Expr) := mkApp2 (mkConst f) a b
  for (what, x) in [("a metavariable", Expr.mvar ⟨`m⟩), ("a variable of no binder", .bvar 3)] do
    let away (k : Nat) := mkApp (.lam `x nat (n k) .default) x
    for (f, a, b) in [(``Nat.mul, 100000, 100000), (``Nat.pow, 3, 40), (``Nat.sub, 100, 3), (``Nat.beq, 7, 7), (``Nat.gcd, 12, 18)] do
      let w ← answer (Kernel.whnf env {} (op f (away a) (n b))) fun e => return toString (← Meta.ppExpr e)
      IO.println s!"{what}, whnf {f}: {w}"
    let same (s : String) (t u : Expr) := do
      for (t, u) in [(t, u), (u, t)] do
        IO.println s!"{what}, {s}: {← answer (Kernel.isDefEq env {} t u) (return toString ·)}"
    let t := op ``Nat.mul (away 100000) (n 100000)
    same "the product" t (n 10000000000)
    same "another number" t (n 10000000001)
    same "another product" t (op ``Nat.mul (n 10000) (n 1000000))
    same "less" (op ``Nat.ble (away 10000000) (n 20000000)) (mkConst ``Bool.true)
    same "not less" (op ``Nat.ble (away 30000000) (n 20000000)) (mkConst ``Bool.true)
    same "an unknown constant" (op ``Nat.sub x (n 1)) (op ``Nat.sub (op ``Nat.add (mkConst `gone) (n 1)) (n 1))
    -- The binders around a refused part that Lean's kernel opened a variable for: those whose bodies hold a
    -- variable of a binder further out, or of none.
    let under (t : Expr) (y : Expr) := Expr.lam `x nat (.lam `y nat (.lam `z t y .default) .default) .default
    let (a, b) := (mkApp (n 0) (n 0), mkApp (n 1) (n 1))
    same "a binder's type, none read" (under a (n 0)) (under b (n 0))
    same "a binder's type, the first read" (under a (.bvar 2)) (under b (.bvar 2))
    same "a binder's type, the second read" (under a (.bvar 1)) (under b (n 0))
    same "a binder's type" (under a (x.liftLooseBVars 0 3)) (under b (x.liftLooseBVars 0 3))
