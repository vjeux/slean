import Lean
open Lean Meta Simp

/-!
spec 027 FR27: an exception that code of Lean's the native simp runs throws (here a simproc's
`throwError`) unwinds the engine to the call's caller, who throws it, as Lean's simp passes it
on; a tactic discharger whose `simp` throws fails to discharge (the discharger catches it). In a
child process with `SLEAN_DEBUG=simp-native-stats`, no call is left to the port of Lean's simp:
each is answered natively or throws ("thrown"). (The reference prints no stats.)
-/

opaque foo : Nat → Nat

simproc throwy (foo _) := fun _ => throwError "boom"

/-- error: boom -/
#guard_msgs in
example : foo 1 = foo 1 + 0 := by simp [throwy]

/-- error: `simp` made no progress -/
#guard_msgs in
example (f : Nat → Nat) (h : ∀ x, foo x > 0 → f x = 0) : f 1 = 0 := by
  simp (disch := simp [throwy]) [h]

def dir : System.FilePath := "simp_promote_closure_throws_dir"

def src : String := "
import Lean
open Lean Meta Simp

opaque foo : Nat → Nat

simproc throwy (foo _) := fun _ => throwError \"boom\"

example : foo 1 = foo 1 + 0 := by simp [throwy]

example (f : Nat → Nat) (h : ∀ x, foo x > 0 → f x = 0) : f 1 = 0 := by
  simp (disch := simp [throwy]) [h]
"

/-- The native simp's stats on standard error for the calls left to the port of Lean's simp
(neither answered nor thrown). -/
def leftToMeta (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1
      && (l.splitOn ": thrown: ").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ClosureThrows.lean"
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
