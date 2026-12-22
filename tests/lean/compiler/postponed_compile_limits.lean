module

/-!
spec 023 FR95: compiling a postponed definition when it is first run says "Failed to compile" before an
error of the compiler, and not before a limit's (`Core.prependError`, whose `catch` passes a limit on).
-/

set_option compiler.postponeCompile true

def big (x : Nat) : Nat :=
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  (fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) ((fun y => y * y + x) (
  x))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- The definition elaborated under the default limit; the compiler runs out.
/-- error: (deterministic) timeout at -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 12 in
#eval big 0

/-- info: 0 -/
#guard_msgs in
#eval big 0
