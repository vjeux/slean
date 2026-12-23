/-!
spec 027 FR27: where Lean's simp throws on a limit, the native engine throws Lean's exception
at the call's syntax: `maxSteps` (``throwError "`simp` failed: maximum number of steps
exceeded"``) and `maxRecDepth` (`withIncRecDepth`'s runtime exception, which `mainCore`'s
`withCatchingRuntimeEx` reports as a nested error). In a child process with
`SLEAN_DEBUG=simp-native-stats`, no call is left to the port of Lean's simp: each is answered
natively or throws ("thrown"). (The reference prints no stats.)
-/

/-- error: `simp` failed: maximum number of steps exceeded -/
#guard_msgs in
example (a : Nat) : a + 0 + 0 + 0 + 0 + 0 + 0 + 0 = a := by
  simp (config := { maxSteps := 3 })

def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + 0

/--
error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : True := by
  set_option maxRecDepth 40 in
  have : deep 30 = 0 := by simp [deep]
  trivial

def dir : System.FilePath := "simp_promote_limits_dir"

def src : String := "
example (a : Nat) : a + 0 + 0 + 0 + 0 + 0 + 0 + 0 = a := by
  simp (config := { maxSteps := 3 })

def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + 0

example : True := by
  set_option maxRecDepth 40 in
  have : deep 30 = 0 := by simp [deep]
  trivial
"

/-- The native simp's stats on standard error for the calls left to the port of Lean's simp
(neither answered nor thrown). -/
def leftToMeta (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1
      && (l.splitOn ": thrown: ").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Limits.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match leftToMeta out.stderr with
  | [] => IO.println "no simp call left to Meta"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
