/-!
spec 001 FR6: a trace node's ✅️/❌️/💥️ is Lean's `ExceptToTraceResult` instance for the node's
result type. An `Elab.step` node whose term holds a synthetic `sorry` (an error the elaborator
recovered from) is a failure (❌️), as stock shows it; one whose term has none is a success (✅️).
-/

set_option trace.Elab.step true in
example : Nat := foo + 1
set_option trace.Elab.step true in
example : True := trivial
