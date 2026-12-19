/-!
spec 027 FR27: the native `simp` (Step 4a) runs a `Simp.main` call whose methods `mkMethods` did
not make (a tactic's own: `norm_cast`'s and `push_cast`'s, `ac_nf`'s, one a file builds): it
traverses the term and hands each `pre`, `post`, `dpre`, `dpost` and `discharge?` call to Lean, the
term and the context where the engine has moved it (`parent?`, `dischargeDepth`, `inDSimp`) going
over to the closure, run in the `SimpM` the call answers for, and its answer coming back. A file
elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose
native result (the expression and the proof) differs from Meta's, and none the engine declines.
(The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_methods_dir"

def src : String := "
import Lean
open Lean Meta Elab Tactic

theorem nc1 (a b : Nat) (h : (a : Int) + (b : Int) = 10) : a + b = 10 := by
  norm_cast at h

theorem nc2 (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  push_cast
  rfl

theorem nc3 (a b c : Nat) (h : a < b) : ((a : Int) + c < (b : Int) + c) := by
  norm_cast
  omega

theorem ac1 (a b c : Nat) : a + (b + c) = c + (b + a) := by
  ac_nf

/-- A tactic that simplifies the goal with methods of its own: `pre` turns `x * 1` into `x`
(`Nat.mul_one`), `post` is `postDefault`. -/
elab \"my_simp\" : tactic => do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := {
    pre := fun e => do
      match_expr e with
      | HMul.hMul _ _ _ _ x one =>
        if one.isAppOfArity ``OfNat.ofNat 3 && (one.getArg! 1).rawNatLit? == some 1 then
          let p ← mkAppM ``Nat.mul_one #[x]
          return .visit { expr := x, proof? := some p }
        return .continue
      | _ => return .continue
    post := Simp.postDefault #[]
    discharge? := Simp.dischargeDefault?
  }
  let (r, _) ← Simp.main (← goal.getType) ctx (methods := methods)
  match r.proof? with
  | some p => replaceMainGoal [← goal.replaceTargetEq r.expr p]
  | none => replaceMainGoal [← goal.replaceTargetDefEq r.expr]
  evalTactic (← `(tactic| try trivial))

theorem ms1 (a b : Nat) : a * 1 + b * 1 = b + a := by
  my_simp
  omega

theorem ms2 (f : Nat → Nat) (a : Nat) : (fun x => f (x * 1)) a = f a := by
  my_simp
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Methods.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing simp"
  | ls => IO.println s!"differing simp:\n{String.intercalate "\n" ls}"
