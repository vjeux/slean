import Lean

/-!
spec 027 FR20: an environment made of a kernel's (`Environment.ofKernelEnv`, the one a kernel
exception carries) has no realization context for its imported constants, so asking for the argument
information of one throws, whatever question of Meta's asks. The output is reference Lean's.
-/

open Lean Meta

def f (n : Nat) : Nat := n
/-- `Nat → Nat`, by a recursion on an equation. -/
def T (h : f 1 = 1) : Type := Eq.rec (motive := fun (_ : Nat) (_ : f 1 = _) => Type) (Nat → Nat) h
axiom ax : f 1 = 1
axiom g (h : f 1 = 1) : T h
/-- Of this file: its information is worked out in the question's own context. -/
def local2 (a b : Nat) : Prop := a = b

/-- `x` in an environment as a kernel exception carries. -/
def inKernelEnv (x : MetaM MessageData) : MetaM Unit := do
  let env ← getEnv
  setEnv (.ofKernelEnv env.toKernelEnv)
  let r ← try x catch ex => pure m!"throws {ex.toMessageData}"
  let r ← (← addMessageContext r).toString
  setEnv env
  logInfo r

run_meta do
  let n (k : Nat) := mkRawNatLit k
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  inKernelEnv do return m!"{(← getFunInfo (mkConst ``Eq [1])).getArity}"
  inKernelEnv do return m!"{(← getFunInfo (mkConst ``local2)).getArity}"
  inKernelEnv do return m!"{(← getFunInfoNArgs (mkConst ``Nat.add) 1).getArity}"
  inKernelEnv do
    let u ← mkFreshLevelMVar
    return m!"{(← getFunInfo (mkConst ``Eq [u])).getArity}"
  inKernelEnv do return m!"{← isDefEq (eq (n 1) (n 2)) (eq (n 1) (n 2))}"
  inKernelEnv do return m!"{← isDefEq (eq (n 1) (n 2)) (eq (n 1) (n 3))}"
  inKernelEnv do return m!"{← isDefEq (eq (n 1) (mkApp (mkConst ``f) (n 2))) (eq (n 1) (n 2))}"
  inKernelEnv do return m!"{← isDefEq (mkApp2 (mkConst ``local2) (n 1) (mkApp (mkConst ``f) (n 2))) (mkApp2 (mkConst ``local2) (n 1) (n 2))}"
  inKernelEnv do return m!"{← whnf (mkApp (mkConst ``T) (mkConst ``ax))}"
  inKernelEnv do return m!"{← inferType (mkApp2 (mkConst ``g) (mkConst ``ax) (n 3))}"
  inKernelEnv do return m!"{← whnf (mkNatAdd (n 1) (n 2))}"
  inKernelEnv do return m!"{(← simp (mkNatAdd (n 1) (n 0)) (← Simp.mkContext)).1.expr}"
  inKernelEnv do return m!"{← synthInstance (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat))}"
  inKernelEnv do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let b ← isDefEq (eq (n 1) m) (eq (n 1) (n 2))
    return m!"{b} {← instantiateMVars m}"
  inKernelEnv do
    let (e, _) ← dsimp (eq (n 1) (mkApp (mkConst ``f) (n 2))) (← Simp.mkContext)
    return m!"{e}"
  inKernelEnv do return m!"{← ppExpr (mkApp2 (mkConst ``g) (mkConst ``ax) (n 3))}"
  inKernelEnv do return m!"{← kabstract (eq (n 1) (mkApp (mkConst ``f) (n 2))) (mkApp (mkConst ``f) (n 2))}"
  inKernelEnv do return m!"{← (do let s ← mkFreshExprMVar (eq (n 1) (n 1)); s.mvarId!.refl; instantiateMVars s)}"
