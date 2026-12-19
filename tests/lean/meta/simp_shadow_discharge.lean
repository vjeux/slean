/-!
spec 027 FR21: the native `simp` (Step 4a) gives Meta's result when a theorem's hypotheses go to
the default discharger (`synthesizeArgs`'s `discharge?'`: past `maxDischargeDepth` nothing, one
level deeper, the cache as it was after (`withPreservedCache`), `usedTheorems` put back on a
failure; `dischargeDefault?`: the hypothesis simplified, at `True` `mkOfEqTrue` of its proof,
`dischargeRfl` of an equation with a metavariable head). A file elaborated in a child process
with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the expression
and the proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_discharge_dir"

def src : String := "
theorem sub_add_one (n : Nat) (h : 0 < n) : n - 1 + 1 = n := by omega

example (n : Nat) (h : 0 < n) : n - 1 + 1 = n := by simp [sub_add_one, h]

example (a : Nat) (h : 0 < a) : a / a = 1 := by simp [Nat.div_self, h]

example (a b : Nat) (h : a ≤ b) : a - b = 0 := by simp [Nat.sub_eq_zero_of_le, h]

example (xs : List Nat) (h : xs.length = 3) (f : Nat → Nat) : f (xs.length - 1) = f 2 := by simp [h]

example (n : Nat) (a b : Nat) (h : n = 2) : (if n = 2 then a else b) = a := by simp [h]

example (x : Nat) (h : x ≠ 0) (f : Nat → Nat) : f (x - 1 + 1) = f x := by
  simp [Nat.sub_one_add_one h]

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by simp [Nat.sub_add_cancel, h]

example (a b : Nat) (h : b ≤ a) (f : Nat → Nat) : f (a - b + b) = f a := by
  simp [Nat.sub_add_cancel h]
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Discharge.lean"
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
