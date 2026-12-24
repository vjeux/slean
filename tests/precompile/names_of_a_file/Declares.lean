module
import Of.Hides
import Of.User
meta import Of.Hides
meta import Of.User
/-! `Of.Deep` is here only by its code, for what `hides` runs, and has a `deep` that returns a number. The file declares a
function of that name, which returns a text. (`#guard` takes no such function.) -/
public meta def deep (n : Nat) : String := s!"own {n}"
theorem right : deep 1 = "own 1" := by native_decide
theorem closedOver : [1, 2].map deep = ["own 1", "own 2"] := by native_decide
/-- info: #["own 0", "own 1"] -/
#guard_msgs in #eval (Array.range 2).map deep
/-- info: "own 7" -/
#guard_msgs in #eval (Task.spawn fun _ => deep 7).get
#guard hides 1 == 1001
#guard viaSlow 1 == 1001
theorem hidden : (hides 1, viaSlow 1) = (1001, 1001) := by native_decide
/-- Compiled once it has run often. -/
meta def often : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => often n (((deep s).length + hides s) % 1000)
theorem compiled : often 5000 3 = Nat.repeat (fun s => (4 + (toString s).length + s) % 1000) 5000 3 := by native_decide
