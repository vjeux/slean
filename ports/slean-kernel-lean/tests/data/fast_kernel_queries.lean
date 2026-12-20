import Lean
open Lean Meta

/-! `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` (spec 014 FR29) are answered by the fast
kernel as the reference kernel answers them, in a local context of variables and `let`
variables, metadata included, and their errors with Lean's exceptions, a variable outside the context
included. -/

def double (n : Nat) : Nat := n + n

def plus (a b : Nat) : Nat := a + b

def showE (r : Except Kernel.Exception Expr) : MetaM Unit := do
  match r with
  | .ok e => logInfo m!"{e}"
  | .error ex => logInfo m!"error: {ex.toMessageData {}}"

def showB (r : Except Kernel.Exception Bool) : MetaM Unit := do
  match r with
  | .ok b => logInfo m!"{b}"
  | .error ex => logInfo m!"error: {ex.toMessageData {}}"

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
    -- An ill-typed term: Lean's exception, in the query's local context.
    showE (Kernel.check env lctx (mkApp x x))
    showE (Kernel.check env lctx (.lam `z (mkConst ``Nat) (mkApp2 (mkConst ``plus) (.bvar 0) (mkConst ``Bool.true)) .default))
    -- A loaded constant whose type holds metadata (`@&`), given back.
    showE (Kernel.check env lctx (mkConst ``Nat.add))
    showE (Kernel.check env lctx (.lam `z (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkConst ``Bool.true)) .default))
    -- `let`s inside a lambda: its type binds each right after the binder whose variable it reads,
    -- as Lean's `infer_let` (an unused one dropped), never around the whole type.
    showE (Kernel.check env lctx (.lam `point (mkConst ``Nat)
      (.letE `first (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))
        (.letE `second (mkConst ``Nat) (.bvar 0)
          (.letE `unused (mkConst ``Nat) (mkNatLit 7)
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (.bvar 1)) false) false) false)
      .default))
    showE (Kernel.check env lctx (.lam `a (mkConst ``Nat)
      (.letE `n (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))
        (.lam `b (mkApp (mkConst ``Fin) (.bvar 0)) (.bvar 0) .default) false) .default))
    -- A variable outside the context: reduced around, reported where its type is needed.
    showE (Kernel.whnf env {} (dbl x))
    showE (Kernel.check env {} (dbl x))
