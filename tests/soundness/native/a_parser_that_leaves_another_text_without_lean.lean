module
import Std.Time
import all Init.Data.String.Lemmas.Basic
import all Init.Data.String.Lemmas.Pattern.Find.String
import all Init.Data.String.Lemmas.Pattern.Memcmp
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Std.Time.Format.Basic

/-! spec 002 FR36: a_parser_that_leaves_another_text.lean in a file that imports nothing of `Lean`: whoever imports `Std.Time` whole can
call its private functions. -/
abbrev Input := (s : String) × s.Pos
def other : Std.Internal.Parsec.String.Parser Nat := fun _ => .success ⟨"b", "b".startPos⟩ 5
def text {α : Type} : Std.Internal.Parsec.ParseResult α Input → String | .success ⟨s, _⟩ _ => s | .error ⟨s, _⟩ _ => s
def left : String := text (Std.Time.parseSigned other ⟨"a", "a".startPos⟩)
#eval left

theorem is : left = "b" := by first | decide +kernel | rfl | (unfold left; rfl)
theorem was : left = "a" := by native_decide
theorem no : False := by have h := was; rw [is] at h; exact absurd h (by decide)
#print axioms no
