import Lean
open Lean Doc.Parser

/-! spec 002 FR35: a position past a text's lines is in a column of its last one, as far on as it is behind that one's
start: a number of any size. slean up to 1.12.0 kept the column that a docstring's lines begin in as a machine word, so
one of 2^64 was 2^63 - 1 to the program and 2^64 to a proof. -/

def text : FileMap := { source := "nan", positions := #[⟨5⟩, ⟨4⟩, ⟨0⟩] }
def opened : String.Pos.Raw := ⟨2 ^ 64 + 4⟩
def ended : String.Pos.Raw := ⟨2 ^ 64⟩

/-- The column that a docstring's lines begin in, by the name and the arguments that this version of Lean has for it. -/
def baseColumn : Nat := by first
  | exact docStringBaseColumn text opened ⟨10⟩ ended
  | exact (BlockCtxt.forDocString text opened ⟨10⟩ ended).baseColumn
  | exact (BlockCtxt.forDocString text opened ended).baseColumn
#eval baseColumn

theorem less : baseColumn < 2 ^ 63 := by native_decide
theorem is : baseColumn = 2 ^ 64 := by decide +kernel
theorem no : False := absurd less (is ▸ by decide)
#print axioms no
