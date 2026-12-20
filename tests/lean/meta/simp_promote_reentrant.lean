/-!
spec 027 FR27: a `Simp.main` call a closure the native simp runs makes (here `disch := simp`, a
tactic discharger whose `simp` discharges a theorem's hypothesis) is answered by the engine too,
on a session of its own, while the outer call's waits for the closure. In a child process with
`SLEAN_DEBUG=simp-native-stats`, the output is the reference's and every call, the nested ones
included, is answered natively. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_reentrant_dir"

def src : String := "
example (f : Nat → Nat) (h : ∀ n, n > 0 → f n = 1) : f 2 = 1 := by
  simp (disch := simp) [h]

theorem t (f : Nat → Nat) (g : Nat → Nat) (h : ∀ n, n + 0 > 0 → f n = g n) (hg : g 3 = 7) :
    f 3 = 7 := by
  simp (disch := simp) [h, hg]
#print axioms t
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Reentrant.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
