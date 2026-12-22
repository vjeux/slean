/-!
spec 027 FR27: a custom discharger the native simp calls on a side condition naming a
metavariable the engine made (`h`'s `m`, which the rewritten term does not determine) meets it
declared in Lean's metavariable context, as Meta's run would have made it, and the value the
discharger gives it (`assumption` unifies `?m < 5` with `hp`) comes back to the engine: in a
child process with `SLEAN_DEBUG=simp-native-stats`, no call reports a decline. (The reference
prints no stats.)
-/

def dir : System.FilePath := "simp_promote_export_mvars_dir"

def src : String := "
example (f g : Nat → Nat) (h : ∀ n m, m < n → f n = g n) (hp : 3 < 5) : f 5 = g 5 := by
  simp (discharger := assumption) [h]

example (f g : Nat → Nat) (h : ∀ n m, m < n → f n = g n) (hp : 3 < 5) :
    f 5 + f 5 = g 5 + g 5 := by
  simp (discharger := assumption) [h]
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ExportMVars.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
