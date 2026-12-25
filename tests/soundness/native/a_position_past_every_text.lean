module
import Lean
import all Lean.Environment
import all Lean.Parser.Types
import all Lean.Parser.Basic
open Lean Parser

/-! spec 002 FR35: a parser that goes back gives its state the position that it had, one past every text too. slean up to 1.12.0
kept it in a machine word, so a state at 2^64 came back at 2^63 - 1 in a program and at 2^64 in a proof. -/

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def context : ParserContext :=
  { toParserContextCore := { toInputContext := default, env := .ofKernelEnv environment, options := {}, prec := 0, tokens := {} } }
def state : ParserState := { pos := ⟨2 ^ 64⟩, cache := { tokenCache := {}, parserCache := {} } }
def fails : ParserFn := fun _ s => s.setError { unexpected := "no" }

def back : Nat := (atomicFn fails context state).pos.byteIdx
#eval back

theorem less : back < 2 ^ 64 := by native_decide
theorem is : back = 2 ^ 64 := by decide +kernel
theorem no : False := absurd less (is ▸ by decide)
#print axioms no
