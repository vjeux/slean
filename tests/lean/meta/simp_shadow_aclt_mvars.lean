/-!
spec 027 FR27: the native `simp` (Step 4a) answers where it declined before: `acLt` of two
metavariables compares their ids' names (`Name.lt`), as Lean's `lexSameCtor` does (the engine
names the metavariables it makes from Meta's generator, after the question's): `simpa` with a
permutation theorem on a term whose arguments are metavariables. A file elaborated in a child
process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result differs
from Meta's, and none the engine declines. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_aclt_mvars_dir"

def src : String := "
example (k m n : Nat) : Nat.lcm (m * n) k ∣ Nat.lcm m k * Nat.lcm n k := by
  simpa [Nat.lcm_comm, Nat.mul_comm] using Nat.lcm_mul_right_dvd_mul_lcm _ _ _
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "AcLtMVars.lean"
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
