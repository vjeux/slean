/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result on raw projections (`simpProj`:
`reduceProj?`, else the structure simplified with the proof through `Eq.ndrec` at the motive
`fun s => e = s.i` when the projection's type is free of the structure), here made by
`delta`-unfolding projection functions. A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the expression and the
proof) differs from Meta's. (The reference prints no shadow count.)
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

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Proj.lean"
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
