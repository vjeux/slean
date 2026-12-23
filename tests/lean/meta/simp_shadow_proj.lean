/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result on raw projections (`simpProj`:
`reduceProj?`, else the structure simplified with the proof through `Eq.ndrec` at the motive
`fun s => e = s.i` when the projection's type is free of the structure), here made by
`delta`-unfolding projection functions. A file elaborated in a child process with
`SLEAN_DEBUG=simp-native-stats` answers every call natively, none declined. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_shadow_proj_dir"

def src : String := "
example (p : Nat × Nat) (h : p = (2, 3)) : p.1 = 2 := by
  delta Prod.fst
  simp [h]

example (p : Nat × Nat) (f : Nat → Nat) (h : ∀ x, f x = x) : (f p.1, p.2).1 = p.1 := by
  delta Prod.fst
  simp [h]

structure Box (α : Type) where
  val : α
  tag : Nat

example (b : Box Nat) (h : b.tag = 0) (g : Box Nat → Box Nat) (hg : ∀ c, g c = c) : (g b).tag = 0 := by
  delta Box.tag
  simp [hg, h]
"

/-- The native simp's stats on standard error (none from the reference): the calls it
declined. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Proj.lean"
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
