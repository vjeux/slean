-- skip-leanchecker
-- #20: Spec::validate must reject cross-environment speculation with Runtime.markPersistent + setMainModule
import Lean
open Lean

def s0 : Expr := Expr.sort 0
def Fty : Expr := Expr.forallE `p (Expr.sort 0) (Expr.bvar 0) .default
def Tty : Expr := Expr.forallE `p (Expr.sort 0)
  (Expr.forallE `h (Expr.bvar 0) (Expr.bvar 1) .default) .default
def Tproof : Expr := Expr.lam `p (Expr.sort 0)
  (Expr.lam `h (Expr.bvar 0) (Expr.bvar 0) .default) .default

def mkDef (n : Name) (val : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := s0, value := val,
              hints := .abbrev, safety := .safe }
def mkThm (n : Name) : Declaration :=
  .thmDecl { name := n, levelParams := [], type := Expr.const `foo [], value := Tproof }

def addCheckedIO (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 100000 100000 d none (doCheck := true) with
  | .ok e => return e
  | .error _ => throw (IO.userError "addDeclCore failed")

def addUncheckedIO (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 100000 100000 d none (doCheck := false) with
  | .ok e => return e
  | .error _ => throw (IO.userError "addDeclCore unchecked failed")

unsafe def runProbe (sameHeader : Bool) : IO Unit := do
  let e0 ← mkEmptyEnvironment
  let e1 ← addCheckedIO e0 (mkDef `False Fty)
  let e2 ← addUncheckedIO e1 (mkDef `foo (Expr.const `c []))
  let _ ← Runtime.markPersistent e2.toKernelEnv
  let envA ← addCheckedIO e2 (mkDef `c Tty)
  let _ ← Runtime.markPersistent envA.toKernelEnv
  let eB0 := if sameHeader then e2 else e2.setMainModule `EnvB
  let envB ← addCheckedIO eB0 (mkDef `c Fty)
  let _ ← addCheckedIO envA (mkThm `warmSync)
  let opts : Options := ({} : Options).setBool `Elab.async true
  let ctx : Core.Context := { fileName := "probe.lean", fileMap := default, options := opts }
  let (_, cst) ← Core.CoreM.toIO (ctx := ctx) (s := { env := envA }) do
    setEnv envA
    Lean.addDecl (mkThm `warm)
    let _ ← IO.wait (← getEnv).checked
    IO.sleep 100
    let res ← Lean.Core.liftIOCore envB.promiseChecked
    setEnv res.mainEnv
    Lean.addDecl (mkThm `boom)
    IO.sleep 150
    Lean.Core.liftIOCore (res.commitChecked res.asyncEnv)
    let eFinal ← getEnv
    let _ ← Lean.Core.liftIOCore (IO.wait eFinal.checked)
    let kfinal := eFinal.toKernelEnv
    if let some (.thmInfo _) := kfinal.find? `boom then
      throw (IO.userError "UNSOUND: boom accepted as theorem")
  let snapMsgs := cst.snapshotTasks.foldl (· ++ ·.get.getAll.foldl (· ++ ·.diagnostics.msgLog) .empty) .empty
  if !(cst.messages ++ snapMsgs).hasErrors then
    throw (IO.userError "expected kernel error")

#eval runProbe false
#eval runProbe true
