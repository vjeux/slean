/-!
spec 027 FR27: `simp` on a dependent `let` (`simpLet` with `zeta` off) runs natively: `letToHave`
(the body type-checked with zeta-delta tracking) makes `have`s of the `let`s whose values the body
does not need, which `simpHaveTelescope` then simplifies; a `let` whose value is needed
(`rfl : x = 5`) stays and is only `dsimp`ed, with the `have`s inside it; `letToHave` off leaves
the `let` to `dsimp`. The goals and the printed proof are the reference's, and a file elaborated
in a child process with `SLEAN_DEBUG=simp-shadow` reports no differing call and no call declined.
(The reference prints no shadow count.)
-/

example (n m : Nat) : (let x := n + 0; x + 0) = m := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (m : Nat) (f : (n : Nat) → n = 5 → Nat) : (let x := 5; f x rfl + 0) = m := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) (f : (n : Nat) → n = 5 → Nat) :
    (let x := 5; let y := n + 0; f x rfl + y) = m := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (let x := n + 0; let y := x + 0; y + x) = m := by
  simp -zeta only [Nat.add_zero]
  trace_state
  sorry

example (n m : Nat) : (let x := n + 0; x + 0) = m := by
  simp -zeta -letToHave only [Nat.add_zero]
  trace_state
  sorry

theorem let_to_have_proof (n : Nat) : (let x := n + 0; x + 0) = n := by
  simp -zeta only [Nat.add_zero]
  rfl
#print let_to_have_proof

def dir : System.FilePath := "simp_shadow_let_to_have_dir"

def src : String := "
example (n m : Nat) : (let x := n + 0; x + 0) = m := by
  simp -zeta only [Nat.add_zero]
  sorry

example (m : Nat) (f : (n : Nat) → n = 5 → Nat) : (let x := 5; f x rfl + 0) = m := by
  simp -zeta only [Nat.add_zero]
  sorry

example (n m : Nat) (f : (n : Nat) → n = 5 → Nat) :
    (let x := 5; let y := n + 0; f x rfl + y) = m := by
  simp -zeta only [Nat.add_zero]
  sorry

example (n m : Nat) : (let x := n + 0; let y := x + 0; y + x) = m := by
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
  let file := dir / "LetToHave.lean"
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
