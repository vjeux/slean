/-!
spec 027 FR27: past the elaboration's `maxHeartbeats`, the native `simp` throws Lean's exception
itself (`checkSystem`'s, at `simp`, or at `Lean.Meta.acLt` in an AC comparison, whose steps
charge heartbeats as Lean's `lpo` checks them), where it left the call to the port of Lean's
simp. In a child process with `SLEAN_DEBUG=simp-native-stats`, the call ends in the engine's own
exception, no decline. (The reference prints no stats.)
-/

axiom sumRange (n : Nat) (f : Nat → Nat) : Nat
axiom sumRange_add (m n) (f : Nat → Nat) :
  sumRange (m + n) f = sumRange m f + sumRange n (f <| m + ·)

/--
error: Tactic `simp` failed with a nested error:
(deterministic) timeout at `«Lean.Meta.acLt»`, maximum number of heartbeats (20000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example (k : Nat) (a : Fin (1 + k + 1) → Nat) :
    0 ≤ sumRange (1 + k + 1) (fun i =>
        if h : i < 1 + k + 1 then a ⟨i, h⟩ else 0) := by
  simp only [Nat.add_comm, sumRange_add]

def dir : System.FilePath := "simp_promote_heartbeats_dir"

def src : String := "
axiom sumRange (n : Nat) (f : Nat → Nat) : Nat
axiom sumRange_add (m n) (f : Nat → Nat) :
  sumRange (m + n) f = sumRange m f + sumRange n (f <| m + ·)

set_option maxHeartbeats 20000 in
example (k : Nat) (a : Fin (1 + k + 1) → Nat) :
    0 ≤ sumRange (1 + k + 1) (fun i =>
        if h : i < 1 + k + 1 then a ⟨i, h⟩ else 0) := by
  simp only [Nat.add_comm, sumRange_add]
"

/-- The native simp's stats on standard error (none from the reference): the lines of the calls
it declined (an exception it threw itself is no decline). -/
def declined (err : String) : List String :=
  ((err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow declined").length > 1).filter
    fun l => (l.splitOn ": promoted").length == 1 && (l.splitOn "declined: thrown:").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Heartbeats.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match declined out.stderr with
  | [] => IO.println "no call declined"
  | ls => IO.println s!"declined:\n{String.intercalate "\n" ls}"
