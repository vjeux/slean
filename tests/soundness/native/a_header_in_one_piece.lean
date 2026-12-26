import Lean
/-!
The header of `grind`'s list of terms is one text in Lean, whatever is in it. slean's port made a line break in it a piece of its own, so `rfl` saw one
piece and `native_decide` several.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta

/-- Is the header of the trace a text by itself? -/
def one : MessageData → Bool
  | .trace _ (.ofFormatWithInfos _) _ => true
  | _ => false
@[noinline, nospecialize] def app (f : Name → String → Array Expr → Name → Bool → MessageData) (header : String) : Bool := one (f `a header #[] `b true)

theorem defined : app @Grind.ppExprArray "x\ny" = true := rfl
theorem runs : app @Grind.ppExprArray "x\ny" ≠ true := by native_decide
theorem boom : False := runs defined
#print axioms boom
