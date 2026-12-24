module
import Lean
import all Lean.Environment
import all Lean.Parser.Types
import all Lean.Parser.Basic
open Lean Parser

/-! spec 002 FR35: a parser's stack made by hand, whose `drop` is any number. What the two functions that put another `drop` there for
a while give back, and what the stack's own operations say about it. -/

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def context : ParserContext :=
  { toParserContextCore := { toInputContext := default, env := .ofKernelEnv environment, options := {}, prec := 0, tokens := {} } }
def numbers : List Nat := [0, 1, 2, 3, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
def stacks (n : Nat) : List SyntaxStack := [{ raw := #[], drop := n }, { raw := #[.missing], drop := n }, { raw := #[.missing, mkIdent `a], drop := n }]
def state (st : SyntaxStack) : ParserState := { stxStack := st, pos := 0, cache := { tokenCache := {}, parserCache := {} } }
def fails : ParserFn := fun _ s => s.setError { unexpected := "no" }
def pushes : ParserFn := fun _ s => s.pushSyntax (mkIdent `b)
def say (xs : List Nat) : IO Unit := IO.println (toString xs)

#eval numbers.forM fun n => (stacks n).forM fun st => do
  let cached := withCacheFn `x pushes context (state st)
  say [(withResetCacheFn fails context (state st)).stxStack.drop, (withResetCacheFn pushes context (state st)).stxStack.drop, cached.stxStack.drop, cached.stxStack.raw.size]
  say [st.size, st.isEmpty.toNat, (st.push .missing).size, st.pop.size, st.shrink 1 |>.size, (st.extract 0 2).size, st.toSubarray.size]
#eval numbers.forM fun n => IO.println (toString ((stacks n).map fun st => (st.get! 0, st.back)))
