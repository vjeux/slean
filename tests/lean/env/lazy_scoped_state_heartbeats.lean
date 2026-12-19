import Lean

/-!
spec 017 FR23: a scope operation (`namespace`, `section`, `open`, `set_option ... in`) does not
compute a pure scoped extension's imported state, and the command that first uses the state is not
charged the heartbeats of computing it: the reference computes it at import. After scope
operations, each command below is the first to use a large imported state (the simp set,
instances, `grind`'s) under a heartbeat limit far below what building it allocates, and succeeds as
in the reference.
-/

namespace A
section
open Lean

set_option maxHeartbeats 50 in
example (a b : Nat) (h : a = b) : b + 0 = a := by simp [h]

set_option maxHeartbeats 50 in
example : (inferInstance : Add Nat) = ⟨Nat.add⟩ := rfl

set_option maxHeartbeats 50 in
example (a b : Nat) (h : a ≤ b) (h' : b ≤ a) : a = b := by grind

end
end A

#check Nat.add_comm
