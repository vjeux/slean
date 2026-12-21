/-!
spec 027 FR27: the native `simp` (Step 4a) answers `Simp.dsimpMain` too, the call the `dsimp`
tactic makes (`Lean.Meta.dsimp`, `dsimpGoal`): `dsimp` and `dsimp only` with `rfl` theorems, a
dsimproc (`Nat.reduceAdd`), beta, projections of constructor applications and `let` variables,
at a hypothesis and the goal, under binders. A file elaborated in a child process with
`SLEAN_DEBUG=simp-native-stats` reports no call whose native result differs from Meta's, and the same
file elaborated with the engine answering gives the goals Meta gives. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_shadow_dsimp_entry_dir"

def src : String := "
def double (n : Nat) : Nat := n + n

@[simp] theorem double_eq (n : Nat) : double n = n + n := rfl

example (n : Nat) : double (2 + 3) = n → n = 10 := by
  dsimp
  intro h
  omega

example (f : Nat → Nat) (h : (fun x => f x) 1 = 2) : f 1 = 2 := by
  dsimp at h
  exact h

example (p : Nat × Nat) (h : (p.1, p.2).1 = 3) : p.1 = 3 := by
  dsimp only at h
  exact h

example (a b : Nat) : (a, b).2 + (2 + 2) = b + 4 := by
  dsimp only [Nat.reduceAdd]

example : ∀ (n : Nat), (fun k => k + 0) n = n := by
  dsimp
  intro n
  rfl

example (a : Nat) (xs : List Nat) : (a :: xs).length = xs.length + 1 := by
  dsimp only [List.length_cons]

example (n : Nat) : (let m := n + 1; m * 2) = (n + 1) * 2 := by
  dsimp only
"

/-- The native simp's stats on standard error (none from the reference): the calls it
declined. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DsimpEntry.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #[file.toString] }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
