import Lean
open Lean Meta

/-! spec 014 FR101: `Nat.succ` of something that is `Nat.succ` of something, and so on without an end, for the kernel to bring into
weak head normal form. -/

def says (what : String) (r : Except Kernel.Exception α) : MetaM Unit := do
  let r := match r with
    | .ok _ => "it has a form"
    | .error .deepRecursion => "deep recursion"
    | .error .deterministicTimeout => "deterministic timeout"
    | .error (.other why) => why
    | .error _ => "another error"
  IO.println s!"{what}: {r}"

def succ (e : Expr) : Expr := mkApp (mkConst ``Nat.succ) e

/-- `theorem _ : e = 0 := rfl`, wrong if `e` had a form, in as many heartbeats at most. -/
def declared (e : Expr) (heartbeats : USize) : MetaM (Except Kernel.Exception Kernel.Environment) := do
  let (nat, zero) := (mkConst ``Nat, mkRawNatLit 0)
  let type := mkApp3 (mkConst ``Eq [1]) nat e zero
  let value := mkApp2 (mkConst ``Eq.refl [1]) nat zero
  let hints := .opaque
  return (← getEnv).toKernelEnv.addDeclCore heartbeats 0 (.defnDecl { name := `w, levelParams := [], type, value, hints, safety := .unsafe }) none

/-! A term whose form is the successor of itself. (It's ill-typed, which `Kernel.whnf` doesn't ask.) -/

run_meta do
  let f := Expr.lam `x (mkConst ``Nat) (succ (mkApp (.bvar 0) (.bvar 0))) .default
  says "a term" (Kernel.whnf (← getEnv) {} (mkApp f f))

/-! A constant that is the successor of itself. -/

unsafe def round : Nat := Nat.succ round

run_meta do
  says "a constant" (Kernel.whnf (← getEnv) {} (succ (mkConst ``round)))
  says "a constant, in a declaration" (← declared (mkConst ``round) 100000)

/-! The same without a constant in it, and well-typed. -/

unsafe inductive D where
  | mk (f : D → Nat)
unsafe def D.app : D → D → Nat
  | .mk f, d => f d
unsafe def om : D := .mk fun x => Nat.succ (x.app x)

run_meta do
  says "a function applied to itself" (← declared (mkApp2 (mkConst ``D.app) (mkConst ``om) (mkConst ``om)) 100000)

/-! Another value each time. -/

unsafe def up (n : Nat) : Nat := Nat.succ (up (Nat.succ n))

run_meta do
  says "another one each time" (← declared (mkApp (mkConst ``up) (mkRawNatLit 0)) 100000)
