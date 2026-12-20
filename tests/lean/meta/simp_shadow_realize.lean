/-!
spec 027 FR27: the native `simp` (Step 4a) needs a constant Meta's call realizes where the engine
meets it: `pick`'s `congr_simp` theorem (`mkCongrSimpForConst?`, its reserved name's action), its
first use here. The run declines for it, Lean realizes it outside the run, and the engine runs the
call again. A file elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no
`Simp.main` call whose native result differs from Meta's, and none the engine declines. (The
reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_realize_dir"

def src : String := "
def pick (p : Prop) [Decidable p] (a b : Nat) : Nat := if p then a else b

example (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) (a b : Nat) :
    pick p a b = pick q a b := by
  simp only [h]

example (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) (a b : Nat) :
    pick p a (pick p b a) = pick q a (pick q b a) := by
  simp only [h]
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Realize.lean"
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
