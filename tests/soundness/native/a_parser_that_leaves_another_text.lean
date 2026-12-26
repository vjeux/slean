import Std.Time
import Lean
open Lean Meta Elab
/-! spec 002 FR36: a parser that a caller gives answers with another text than the one it was given. slean up to 1.12.0 kept the text
that `parseSigned` (private) had begun with, and took only the place in it from the answer. -/
elab "private% " n:ident : term => do mkConstWithFreshMVarLevels (mkPrivateNameCore `Std.Time.Format.Basic n.getId)
abbrev Input := (s : String) × s.Pos
def other : Std.Internal.Parsec.String.Parser Nat := fun _ => .success ⟨"b", "b".startPos⟩ 5
def text : Std.Internal.Parsec.ParseResult α Input → String | .success ⟨s, _⟩ _ => s | .error ⟨s, _⟩ _ => s
def left : String := text ((private% Std.Time.parseSigned) other ⟨"a", "a".startPos⟩)
#eval left

theorem is : left = "b" := by decide +kernel
theorem was : left = "a" := by native_decide
theorem no : False := by have h := was; rw [is] at h; exact absurd h (by decide)
#print axioms no
