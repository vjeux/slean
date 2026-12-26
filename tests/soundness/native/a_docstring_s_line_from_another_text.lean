module
import Lean
import all Lean.DocString.Parser
import all Lean.Parser.Types
import all Lean.Parser.Basic
import all Lean.Environment
import all Lean.Data.Position
open Lean Parser Doc.Parser
/-! spec 002 FR36: a docstring's list begins where nothing but openers of lists and quotes stands before it on its line. Lean reads the
line from where the file map says it starts, by `String.pos!`: from the text's start, after a report, where that is no place in the text. A
file map and a text needn't be of one file. slean went on from the place past the text's end, so it read nothing and let a list begin after
`a `. The first step of the loop decides it, and that one can be unfolded in a proof. -/

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def context : ParserContext :=
  { inputString := "a * b", fileName := "", fileMap := { source := "", positions := #[⟨100⟩] }, endPos := ⟨5⟩, endPos_valid := by decide
    env := .ofKernelEnv environment, options := {}, prec := 0, tokens := {} }
def state : ParserState := { stxStack := .empty, pos := ⟨2⟩, cache := { tokenCache := {}, parserCache := {} } }
def failed : Bool := (lookaheadUnorderedListIndicator {} (fun _ _ s => s) context state).hasError

set_option linter.deprecated false
theorem start (l : Nat) : context.fileMap.lineStart l = ⟨100⟩ := by
  show (if h : l - 1 < 1 then #[(⟨100⟩ : String.Pos.Raw)][l - 1] else _) = _
  by_cases h : l - 1 < 1
  · rw [dif_pos h]; have : l - 1 = 0 := by omega
    simp [this]
  · rw [dif_neg h]; rfl
theorem from0 : context.inputString.pos! ⟨100⟩ = context.inputString.startPos := by decide +kernel
theorem more : (decide (context.inputString.startPos.offset < state.pos) && decide ¬context.inputString.startPos.IsAtEnd &&
    decide (context.inputString.startPos.offset < context.endPos)) = true := by decide +kernel
theorem first : ∀ h, context.inputString.startPos.get h = 'a' := by decide +kernel
theorem key : (onlyBlockOpeners context state).hasError = true := by
  unfold onlyBlockOpeners
  simp only [Id.run, start, from0]
  rw [show ∀ (β : Type) (b : β) (f : Unit → β → Id (ForInStep β)), forIn (m := Id) Loop.mk b f = Loop.forIn Loop.mk b f from fun _ _ _ => rfl]
  rw [Loop.forIn_eq_of_monadTail]
  simp only [more, first, dite_true]
  rfl
theorem stops (q : ParserFn) : (onlyBlockOpeners >> q) context state = onlyBlockOpeners context state := by
  show (if (onlyBlockOpeners context state).hasError then onlyBlockOpeners context state else q context (onlyBlockOpeners context state)) = _
  rw [if_pos key]
theorem is : failed = true := by
  unfold failed lookaheadUnorderedListIndicator
  simp only [stops]
  rw [if_pos key]
  exact key
theorem other : failed = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; exact absurd h (by decide)
#print axioms no
