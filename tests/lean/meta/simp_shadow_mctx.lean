/-!
spec 027 FR27: the native `simp` (Step 4a) leaves Meta's metavariable context as Meta's
`withNewMCtxDepth` does: what a theorem's unification assigned or made is dropped after it (here
`checkAssignment`'s `assignToConstFun` assigning the goal's `?f := fun x => ?n` while trying
`List.map_const'`, which then fails), and a theorem's proof is rejected only for a metavariable of
the theorem's depth (`hasAssignableMVar`): a synthetic opaque one of an outer depth is not, even
under `withAssignableSyntheticOpaque`. A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the expression and the
proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_mctx_dir"

def src : String := "
import Lean

theorem foo {f : Nat → Nat} {l : List Nat} (h : (l.map fun x => f x) ≠ []) : l ≠ [] := by
  intro hl; subst hl; simp at h

example (l : List Nat) (g : Nat → Nat) (h : l.map g ≠ []) : l ≠ [] :=
  foo (by simpa [List.map_const'] using h)

open Lean Meta in
run_meta do
  let nat := mkConst ``Nat
  let w ← mkFreshExprMVar nat .syntheticOpaque
  let l ← mkListLit nat [mkNatLit 1, mkNatLit 2]
  let e ← mkAppM ``Membership.mem #[l, w]
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
  let (r, _) ← withAssignableSyntheticOpaque <| simp e ctx
  w.mvarId!.assign (mkNatLit 2)
  logInfo m!\"{← instantiateMVars r.expr} {r.proof?.isSome}\"
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Mctx.lean"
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
