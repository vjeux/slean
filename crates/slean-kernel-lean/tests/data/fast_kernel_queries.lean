import Lean
open Lean Meta

/-! `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` (spec 014 FR29) are answered by the fast
kernel as the reference kernel answers them, in a local context of variables and `let`
variables, metadata included; an ill-typed term and a variable outside the context are the
reference's. -/

def double (n : Nat) : Nat := n + n

def showE (r : Except Kernel.Exception Expr) : MetaM Unit := do
  match r with
  | .ok e => logInfo m!"{e}"
  | .error _ => logInfo "error"

def showB (r : Except Kernel.Exception Bool) : MetaM Unit := do
  match r with
  | .ok b => logInfo m!"{b}"
  | .error _ => logInfo "error"

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLetDecl `y (mkConst ``Nat) (mkNatLit 3) fun y => do
    let env ← getEnv
    let lctx ← getLCtx
    let dbl := mkApp (mkConst ``double)
    showE (Kernel.whnf env lctx (dbl x))
    showE (Kernel.whnf env lctx (dbl y))
    showE (Kernel.whnf env lctx (mkApp2 (mkConst ``Nat.add) x (mkNatLit 2)))
    showB (Kernel.isDefEq env lctx (dbl y) (mkNatLit 6))
    showB (Kernel.isDefEq env lctx x y)
    showB (Kernel.isDefEq env lctx (dbl x) (mkApp2 (mkConst ``Nat.add) x x))
    showE (Kernel.check env lctx (.lam `z (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (dbl (.bvar 0)) x) .default))
    showE (Kernel.check env lctx y)
    showE (Kernel.check env lctx (mkConst ``List.map [Level.zero, Level.one]))
    showE (Kernel.whnf env lctx (.mdata {} (dbl y)))
    showE (Kernel.whnf env lctx (mkApp (.mdata (KVMap.empty.insert `k (.ofBool true)) (mkConst ``double)) x))
    showE (Kernel.whnf env lctx (mkProj ``String 0 (mkStrLit "ab")))
    -- The reference's: an ill-typed term, a variable outside the context.
    showE (Kernel.check env lctx (mkApp x x))
    showE (Kernel.whnf env {} (dbl x))
