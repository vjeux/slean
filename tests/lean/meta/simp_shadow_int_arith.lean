/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result with `simp +arith` on integers
(`Int.simpRel?`, negated relations included, `simpEq?`, `simpDvd?`, `simpExpr?` over
`Int.Internal.Linear`: atoms sorted by the converse of `Expr.lt`, polynomials normalized with
their coefficients' gcd divided out, unsatisfiable or valid constraints to `False`/`True`), and in
`grind` calls whose numeral casts (`normNatCastNum`, `normIntCastNum`) become integer
constraints. A file elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no
`Simp.main` call whose native result (the expression and the proof) differs from Meta's. (The
reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_int_arith_dir"

def src : String := "
example (x y : Int) : (x + 2 ≤ y + 2) = (x ≤ y) := by simp +arith

example (x : Int) : (2 * x + 4 = 6) = (x = 1) := by simp +arith

example (x y : Int) : ¬ (x < y) ↔ y ≤ x := by simp +arith

example (x y : Int) (f : Int → Int) : f (x + y - x) = f y := by simp +arith

example (x : Int) (h : 2 * x + 1 = 4) : False := by simp +arith at h

example (x y : Int) : (x + y ≤ x + y + 1) = True := by simp +arith

example (a b : Int) (h : 4 * a ≤ 4 * b + 3) : a ≤ b := by simp +arith at h; omega

example (x : Int) : 3 ∣ 6 * x + 9 := by simp +arith

example (x y : Int) (h : 3 * x - 3 * y = 6) : x = y + 2 := by simp +arith at h; omega

example (x : Int) (h : ¬ (x ≥ 5)) : x ≤ 4 := by simp +arith at h; omega

example (x : Int) (h : ¬ (x > 5)) : x ≤ 5 := by simp +arith at h; omega

example (x : Int) (h : x = ((3 : Nat) : Int)) : x = 3 := by grind

example (a : Nat) (h : (a : Int) = ((2 : Nat) : Int) + 1) : a = 3 := by grind

example (x y : Int) (h : x + ((5 : Nat) : Int) = y) : y - x = 5 := by grind

example (x : Int) (h : x = IntCast.intCast (-2 : Int)) : x + 2 = 0 := by grind
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "IntArith.lean"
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
