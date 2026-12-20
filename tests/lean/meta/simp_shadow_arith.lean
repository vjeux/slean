/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result with `arith` (`simpArith`): a file
elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose
native result (the expression and the proof) differs from Meta's. Natural number constraints are
normalized over their atoms (`Nat.Internal.Linear`: `eq_true_of_isValid`, `eq_false_of_isUnsat`,
`eq_of_toNormPoly_eq`), the atoms sorted by `Expr.lt` (free variables by name), a negated `≤`,
`<`, `≥` or `>` turned into a `≤` first (`Nat.not_le_eq` …, then `Eq.trans`), linear terms
normalized (`Expr.eq_of_toNormPoly_eq`), a term whose parent is linear left for the parent
(uncached), and an already normal constraint kept after `Int`'s instance test gives up. (The
reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_arith_dir"

def src : String := "
example (x y : Nat) : x + y + 1 > y := by simp +arith

example (a b : Nat) : 2 * a + b + 3 = b + a + a + 3 := by simp +arith

example (a : Nat) : ¬ (a + 1 ≤ a) := by simp +arith

example (x y : Nat) (h : x + 2 ≤ y + 2) : x ≤ y := by simp +arith at h; exact h

example (x y z : Nat) (h : z + x + 1 ≤ y + x) : z < y := by
  simp +arith at h
  omega

example (a b c : Nat) (f : Nat → Nat) (h : f (a + b + c) = 0) : f (c + b + a) = 0 := by
  simp +arith [h]

example (n : Nat) : ¬ (n + 2 < 1) := by simp +arith

example (x : Nat) (_h : 3 * x + 1 = x + 2 * x + 1) : True := by simp +arith at _h; trivial
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Arith.lean"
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
