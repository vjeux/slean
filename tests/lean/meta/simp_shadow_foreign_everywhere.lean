/-!
spec 027 FR27: the native `simp` (Step 4a) hands Lean the simprocs it does not implement wherever
they run: ones whose pattern matches every term (`WF.paramMatcher` and `WF.matcherPushArg`, in
the `simp` calls that make a well-founded definition's equation theorems), and a `dsimp`'s
dsimprocs, in the context where the engine moved them; it sees the constants they add; and a
theorem whose statement carries `binderNameHint`s gets its right-hand side resolved by Lean
(`Expr.resolveBinderNameHint`, whose fresh names are Lean's macro scopes). A file elaborated in a
child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result
differs from Meta's, and none the engine declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_foreign_everywhere_dir"

def src : String := "
theorem my_all_eq (l : List Nat) (p : Nat → Bool) :
    l.all p = !l.any fun x => binderNameHint x p (!p x) := by
  induction l <;> simp_all

example (l : List Nat) : l.all (fun y => y > 2) = !l.any fun y => !decide (y > 2) := by
  simp only [my_all_eq]

def f : Nat → Nat
  | 0 => 0
  | n+1 => f (n / 2) + 1
termination_by n => n
decreasing_by omega

example : f 0 = 0 := by simp [f]
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Everywhere.lean"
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
