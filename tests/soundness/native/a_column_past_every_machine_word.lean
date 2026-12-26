/-
Two columns past every machine word are two (`checkColEqFn`, spec 002 FR35, spec 040 FR95).
-/
module
import Lean
import all Lean.Parser.Basic
import all Lean.Parser.Types
import all Lean.Data.Position
import all Lean.Environment
open Lean Parser

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def context (m : FileMap) (saved : Nat) : ParserContext :=
  { inputString := "", fileName := "", fileMap := m, endPos := ⟨0⟩, endPos_valid := by decide
    env := .ofKernelEnv environment, options := {}, prec := 0, tokens := {}, savedPos? := some ⟨saved⟩ }
def state (pos : Nat) : ParserState := { stxStack := .empty, pos := ⟨pos⟩, cache := { tokenCache := {}, parserCache := {} } }
def goes (m : FileMap) (saved pos : Nat) : Bool := (checkColEqFn "x" (context m saved) (state pos)).errorMsg.isNone

/-- What the definition says, whatever `toPosition` is. -/
theorem goes_only_where_the_columns_agree (m : FileMap) (a b : Nat) (h : goes m a b = true) :
    (m.toPosition ⟨b⟩).column = (m.toPosition ⟨a⟩).column := by
  by_cases e : (m.toPosition ⟨b⟩).column = (m.toPosition ⟨a⟩).column
  · exact e
  · have : goes m a b = false := by
      show (Option.isNone (ParserState.errorMsg (if (m.toPosition ⟨b⟩).column = (m.toPosition ⟨a⟩).column then state b
        else (state b).mkError "x"))) = false
      rw [if_neg e]; rfl
    exact absurd (this.symm.trans h) (by decide)

def map : FileMap := { source := "", positions := #[⟨0⟩] }
theorem it_goes : goes map (2^64) (2^64 + 1) = true := by native_decide
theorem the_columns_differ : (map.toPosition ⟨2^64 + 1⟩).column ≠ (map.toPosition ⟨2^64⟩).column := by native_decide
theorem boom : False := the_columns_differ (goes_only_where_the_columns_agree map _ _ it_goes)
#print axioms boom
