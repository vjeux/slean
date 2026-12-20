/-!
spec 027 FR27: a tactic's own `Simp.Methods` whose `pre` the native simp calls under one of its
binders (`fun x`) answers with a metavariable it made there (`x + ?m`, `?m` in the local
context with `x`): the engine declares it as Lean's, at that local context, and its
`mkLambdaFVars` reverts `x` from it as Meta's `elimMVarDeps` does (`fun x => x + ?m.2 x`). In a
child process with `SLEAN_DEBUG=simp-native-stats`, the output is the reference's and no call
reports a decline. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_closure_mvar_binder_dir"

def src : String := "
import Lean
open Lean Meta Simp

def preHole : Simproc := fun e => do
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 5).isAppOfArity ``OfNat.ofNat 3 then
    let m ← mkFreshExprMVar (← inferType (e.getArg! 5))
    return .done { expr := mkAppN e.getAppFn (e.getAppArgs.set! 5 m) }
  return .continue

#eval show MetaM Unit from do
  let e ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAdd x (mkNatLit 0))
  let ctx ← Simp.mkContext {} (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.main e ctx (methods := { pre := preHole })
  logInfo m!\"{r.expr}\"
  let ok ← isDefEq r.expr e
  logInfo m!\"{ok}: {← instantiateMVars r.expr}\"
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ClosureMVarBinder.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
