/-!
spec 027 FR27: a `simp` call whose local context holds a `let` variable whose value names a
variable no local context of the question declares (one the context lost) still runs natively:
the question's decoder takes that variable without a declaration, as for the native questions (the
engine fails where it needs one, as Meta throws), instead of skipping the call while collecting
the context. A file elaborated in a child process with `SLEAN_DEBUG=simp-native-stats` reports no
call skipped while collecting the context. (The reference prints no count.)
-/

def dir : System.FilePath := "simp_native_dangling_let_value_dir"

def src : String := "
import Lean
open Lean Meta

run_meta do
  let y ← mkFreshFVarId
  let x ← mkFreshFVarId
  let nat := mkConst ``Nat
  let lctx := (← getLCtx).mkLetDecl x `x nat (mkApp2 (mkConst ``Nat.add) (mkFVar y) (mkNatLit 0))
  let ty ← mkEq (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 0)) (mkNatLit 1)
  let goal ← mkFreshExprMVarAt lctx (← getLocalInstances) ty
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
  let (r, _) ← simpGoal goal.mvarId! ctx
  logInfo m!\"closed: {r.isNone}\"
"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DanglingLetValue.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  let skipped := (out.stderr.splitOn "\n").filter fun l =>
    (l.splitOn "collecting the context").length > 1
  match skipped with
  | [] => IO.println "no call skipped while collecting the context"
  | ls => IO.println s!"skipped:\n{String.intercalate "\n" ls}"
