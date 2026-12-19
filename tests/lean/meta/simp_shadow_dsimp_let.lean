/-!
spec 027 FR27: `dsimp` under a `let` or a `have` (`transformWithCache`'s `visitLet`: each type and
value visited, the variable declared, the body visited, then `mkLetFVars (usedLetOnly := cfg.zeta
|| cfg.zetaUnused) (generalizeNondepLet := false)`) runs natively: a `let`, a `have`, an unused
`let` dropped, a `let` under a `fun`. The goals are the reference's, and a file elaborated in a
child process with `SLEAN_DEBUG=simp-shadow` reports no differing call and no call declined there.
(The reference prints no shadow count.)
-/

example (n m : Nat) : (let x := n + 0; x + 0) = m := by
  dsimp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (have x := n + 0; x + 0) = m := by
  dsimp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (let y := 5; let x := n + 0; x + 0) = m := by
  dsimp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (f g : Nat → Nat) : (fun m => let x := f (m + 0); x + 0) = g := by
  dsimp -zeta only [Nat.add_zero]
  trace_state
  sorry

def dir : System.FilePath := "simp_shadow_dsimp_let_dir"

def src : String := "
example (n m : Nat) : (let x := n + 0; x + 0) = m := by
  dsimp -zeta only [Nat.add_zero]
  sorry

example (n m : Nat) : (have x := n + 0; x + 0) = m := by
  dsimp -zeta only [Nat.add_zero]
  sorry

example (n m : Nat) : (let y := 5; let x := n + 0; x + 0) = m := by
  dsimp -zeta only [Nat.add_zero]
  sorry

example (f g : Nat → Nat) : (fun m => let x := f (m + 0); x + 0) = g := by
  dsimp -zeta only [Nat.add_zero]
  sorry
"

/-- The simp shadow's lines on standard error that report a differing or declined call. -/
def reported (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      (!((l.splitOn "differ 0,").length > 1) || !((l.splitOn "declined 0,").length > 1))

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DsimpLet.lean"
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
