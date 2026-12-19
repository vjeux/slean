/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result where `dsimp` chooses an
if-then-else's branch by its condition's instance (`dreduceIte`, `dreduceDIte`: the condition
simplified to `True` or `False`, then `whnfD` of `decide`), and where `simp +arith` orders atoms
that are variables of binders it entered (`Expr.lt` on the names Meta gives them). A file
elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose
native result (the expression and the proof) differs from Meta's. (The reference prints no shadow
count.)
-/

def dir : System.FilePath := "simp_shadow_dreduce_dir"

def src : String := "
example (g : (n : Nat) → Fin (n + 1) → Nat) : g (if 3 ≤ 2 then 5 else 7) 0 = g 7 0 := by simp

example (g : (n : Nat) → Fin (n + 1) → Nat) : g (if 2 ≤ 3 then 5 else 7) 0 = g 5 0 := by simp

example (g : (n : Nat) → Fin (n + 1) → Nat) : g (if _h : 3 ≤ 2 then 5 else 7) 0 = g 7 0 := by simp

example : ∀ x y : Nat, x + y + 1 = y + x + 1 := by simp +arith

example : ∀ a b : Nat, a + 2 * b ≤ b + a + b + 1 := by simp +arith

example (c : Nat) : ∀ x : Nat, x + c + 1 = c + 1 + x := by simp +arith
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Dreduce.lean"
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
