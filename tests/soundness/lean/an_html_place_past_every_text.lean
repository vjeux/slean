-- min-lean: 4.36.0 HTML in Lean's syntax is new there
import Lean
open Lean

/-! spec 002 FR35: the piece of an HTML text that an error is about lies where Lean puts it, behind 2^64 too. slean up to 1.12.0
added the two places as machine words, so a piece one byte behind 2^64 began at 0 in a program and at 2^64 + 1 in a proof. -/

elab "atomOf" : term => return mkConst (mkPrivateNameCore `Lean.Data.Html.Syntax `Lean.Html.Syntax.subsyntaxNodeAtom)
def text : Syntax := .node .none `k #[.atom (.original "".toRawSubstring ⟨2 ^ 64⟩ "".toRawSubstring ⟨0⟩) "abc"]
def start : Nat := match atomOf text ⟨1⟩ ⟨2⟩ with | Syntax.atom (.synthetic a _ _) _ => a.byteIdx | _ => 7

theorem less : start < 2 ^ 64 := by native_decide
theorem is : start = 2 ^ 64 + 1 := by rfl
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
