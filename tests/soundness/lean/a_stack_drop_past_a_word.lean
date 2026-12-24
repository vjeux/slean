module
import Lean
import all Lean.Environment
import all Lean.Parser.Types
import all Lean.Parser.Basic
open Lean Parser

/-! spec 002 FR35: a parser's stack says how many of its lower elements nobody may see (`drop`). `withStackDrop` puts another number
there while a parser runs, and then the one it found back. slean kept the one it found as a machine word, so a stack with
`drop := 2^63` came back with 2^64 - 1. -/

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def context : ParserContext :=
  { toParserContextCore := { toInputContext := default, env := .ofKernelEnv environment, options := {}, prec := 0, tokens := {} } }
def state (n : Nat) : ParserState := { stxStack := { raw := #[], drop := n }, pos := 0, cache := { tokenCache := {}, parserCache := {} } }
def fails : ParserFn := fun _ s => s.setError { unexpected := "no" }
def after (n : Nat) : Nat := (withResetCacheFn fails context (state n)).stxStack.drop

theorem less : after (2 ^ 63) = 2 ^ 63 + (2 ^ 63 - 1) := by native_decide
theorem is : after (2 ^ 63) = 2 ^ 63 := by decide +kernel
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
