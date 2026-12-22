/-!
spec 027 FR27: a call under a trace class of `Meta` that no step of a simp run traces (the generic
`Meta.debug`, which `grind`'s and `do`'s code use; structural recursion's `Meta.IndPredBelow`) is
answered by the native engine: Lean's simp prints nothing for it. In a child process with
`SLEAN_DEBUG=simp-native-stats`, every call is answered natively. (The reference prints no
stats.)
-/

set_option trace.Meta.debug true in
example (a b : Nat) (h : a = b) : a + 0 = b := by
  simp [h]

def dir : System.FilePath := "simp_promote_meta_debug_trace_dir"

def src : String := "
set_option trace.Meta.debug true in
example (a b : Nat) (h : a = b) : a + 0 = b := by
  simp [h]

set_option trace.Meta.IndPredBelow true in
example (a : Nat) : a * 1 = a := by
  simp
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "MetaDebug.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  IO.println out.stdout
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
