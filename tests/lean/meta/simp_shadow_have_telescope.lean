/-!
spec 027 FR27: `simp` on a `have` telescope (`simpLet`'s `simpHaveTelescope`, `zeta` off) runs
natively, with Lean's terms and proofs: a value simplified (`have_val_congr'`), a body simplified
(`have_body_congr'`), both (`have_congr'`), a fixed `have` whose variable the body's type names
(`have_body_congr_dep'`), an unused `have` dropped (`have_unused'`) and a transitively unused one,
unused ones kept under `zetaUnused` off, and a nested telescope. The goals and the printed proofs
are the reference's, and a file elaborated in a child process with `SLEAN_DEBUG=simp-shadow`
reports no differing call and no call declined. (The reference prints no shadow count.)
-/

example (n m : Nat) : (have x := n + 0; x + 0) = m := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n : Nat) : (have k := n + 0; (0 : Fin (k + 1))) = (0 : Fin (n + 1)) := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (have x := n; m + 0) = m + 1 := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (have x := n; have y := x + 0; m + 0) = m + 1 := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (have x := n; have y := x + 0; m + 0) = m + 1 := by
  simp -zeta -zetaUnused only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (have x := n + 0; have y := x + 0; y + x) = m := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

theorem have_congr_proof (n : Nat) : (have x := n + 0; x + 0) = n := by
  simp -zeta only [Nat.add_zero]
  rfl
#print have_congr_proof

theorem nested_proof (n : Nat) : (have x := n + 0; have y := x; y + 0) = n := by
  simp -zeta only [Nat.add_zero]
  rfl
#print nested_proof

def dir : System.FilePath := "simp_shadow_have_telescope_dir"

def src : String := "
example (n m : Nat) : (have x := n + 0; x + 0) = m := by
  simp -zeta only [Nat.add_zero]
  sorry

example (n : Nat) : (have k := n + 0; (0 : Fin (k + 1))) = (0 : Fin (n + 1)) := by
  simp -zeta only [Nat.add_zero]
  sorry

example (n m : Nat) : (have x := n; have y := x + 0; m + 0) = m + 1 := by
  simp -zeta only [Nat.add_zero]
  sorry

example (n m : Nat) : (have x := n; have y := x + 0; m + 0) = m + 1 := by
  simp -zeta -zetaUnused only [Nat.add_zero]
  sorry

example (n m : Nat) : (have x := n + 0; have y := x + 0; y + x) = m := by
  simp -zeta only [Nat.add_zero]
  sorry
"

/-- The simp shadow's lines on standard error that report a differing or declined call. -/
def reported (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      (!((l.splitOn "differ 0,").length > 1) || !((l.splitOn "declined 0,").length > 1))

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "HaveTelescope.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.println s!"exit {out.exitCode}"
  match reported out.stderr with
  | [] => IO.println "no differing or declined simp"
  | ls => IO.println s!"reported:\n{String.intercalate "\n" ls}"
