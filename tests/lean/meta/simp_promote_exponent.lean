/-!
spec 027 FR27: `Nat.reducePow` and `Int.reducePow` past `exponentiation.threshold` leave the
power as it is and, under `warnExponents`, log `checkExponent`'s warning as Lean does (once,
`logMessageKind`); the native engine answers such calls, the warning logged when the call's
effects are written back. In a child process with `SLEAN_DEBUG=simp-native-stats`, every call
is answered natively. (The reference prints no stats.)
-/

/--
warning: exponent 1000 exceeds the threshold 256, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold
-/
#guard_msgs in
example (x : Nat) (h : x = 2 ^ 1000) : x = 2 ^ 1000 := by
  simp [h]

#guard_msgs in
example (x : Int) (h : x = (2 : Int) ^ 1000) : x = (2 : Int) ^ 1000 := by
  simp (config := { warnExponents := false }) [h]

def dir : System.FilePath := "simp_promote_exponent_dir"

def src : String := "
example (x : Nat) (h : x = 2 ^ 1000) : x = 2 ^ 1000 := by
  simp [h]

example (x : Int) (h : x = (2 : Int) ^ 1000) : x = (2 : Int) ^ 1000 := by
  simp (config := { warnExponents := false }) [h]
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Exponent.lean"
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
