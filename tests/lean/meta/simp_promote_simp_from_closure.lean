/-!
spec 027 FR27: `Simp.simp` called by Lean's code (here a tactic's own `post`, which simplifies
the argument of `id x` itself) is answered by the native engine as `Simp.main`'s calls are, from
the closure the outer native call runs. In a child process with `SLEAN_DEBUG=simp-native-stats`,
the output is the reference's and both calls, the outer `Simp.main` and the closure's
`Simp.simp`, are answered natively. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_simp_from_closure_dir"

def src : String := "
import Lean
open Lean Meta Simp

def postId : Simproc := fun e => do
  if e.isAppOfArity ``id 2 then
    let r ← Simp.simp (e.getArg! 1)
    return .done { expr := r.expr, proof? := ← r.getProof }
  return .continue

#eval show MetaM Unit from do
  let e ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``id #[← mkAdd x (mkNatLit 0)])
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.main e ctx (methods := { post := postId })
  logInfo m!\"{r.expr}\"
"

/-- The calls the native simp answered, from its stats (`none`: no stats, the reference). -/
def promoted (err : String) : Option Nat :=
  ((err.splitOn "\n").filterMap fun l =>
    match l.splitOn "simp-shadow declined " with
    | [_, rest] =>
      match rest.splitOn ": promoted" with
      | [n, _] => n.toNat?
      | _ => none
    | _ => none).head?

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "SimpFromClosure.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match notNative out.stderr, promoted out.stderr with
  | [], none | [], some 2 => IO.println "both calls native"
  | [], some n => IO.println s!"{n} calls native"
  | ls, _ => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
