/-!
spec 027 FR27: a `simp` call made while a trace class the engine's steps never report on is
enabled (here `grind`'s) is answered by the native engine; one under a class of Meta's (here
`Meta.Tactic.simp.rewrite`) is left to the port of Lean's simp, which traces it. In a child
process with `SLEAN_DEBUG=simp-native-stats`, the call under `trace.grind` is answered natively.
(The reference prints no stats.)
-/

set_option trace.grind true in
example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]

set_option trace.Meta.Tactic.simp.rewrite true in
example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]

def dir : System.FilePath := "simp_promote_unrelated_trace_dir"

def src : String := "
set_option trace.grind true in
example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "UnrelatedTrace.lean"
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
