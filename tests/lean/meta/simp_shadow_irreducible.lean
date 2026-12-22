/-!
spec 027 FR27: the native `simp` (Step 4a) never unfolds an `@[irreducible]` definition it is
asked to unfold (`unfoldDefinitionAny?` in Lean/Meta/Tactic/Simp/Main.lean, which Mathlib's
`irreducible_def` relies on): `simp only [foo]` then rewrites with `foo`'s equation theorem, as
Meta does. A file elaborated in a child process with `SLEAN_DEBUG=simp-native-stats` answers every call natively, none declined. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_shadow_irreducible_dir"

def src : String := "
@[irreducible] def foo : Nat := 5

example : foo = 5 := by simp only [foo]

@[irreducible] def bar (n : Nat) : Nat := n + 1

example (n : Nat) : bar n = n + 1 := by simp only [bar]

example (f : Nat → Nat) (h : f 5 = 2) : f foo = 2 := by simp only [foo, h]
"

/-- The native simp's stats on standard error (none from the reference): the calls it
declined. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Irreducible.lean"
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
