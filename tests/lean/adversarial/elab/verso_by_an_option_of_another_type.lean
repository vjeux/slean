module
import Lean
import all Lean.DocString.Parser
import all Lean.Parser.Types
import all Lean.Environment
open Lean Parser Doc.Parser

/-! spec 002 FR36: a module's docstring is parsed by `doc.verso.module` where that option is set, else by `doc.verso`. Lean asks `contains` and then
`getBool`: set to something that is no Boolean, the first option is off and the second one isn't asked. Options are a map of any values. -/
def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def context (o : Options) : ParserContext :=
  { inputString := "", fileName := "", fileMap := .ofString "", endPos := ⟨0⟩, endPos_valid := by decide
    env := .ofKernelEnv environment, options := o, prec := 0, tokens := {} }
def state : ParserState := { stxStack := .empty, pos := 0, cache := { tokenCache := {}, parserCache := {} } }
def yes : ParserFn := fun _ s => s.setPos ⟨1⟩
def no' : ParserFn := fun _ s => s.setPos ⟨2⟩
def values : List (Option DataValue) := [none, some (.ofBool true), some (.ofBool false), some (.ofNat 1), some (.ofString "true"), some (.ofName `true), some (.ofInt 1), some (.ofSyntax .missing)]
def options (m v : Option DataValue) : Options :=
  let o : Options := {}
  let o := match m with | some x => o.insert `doc.verso.module x | none => o
  match v with | some x => o.insert `doc.verso x | none => o
#eval do
  for m in values do
    for v in values do
      let c := context (options m v)
      IO.println s!"module {m} verso {v}: {(ifVersoModuleDocsFn yes no' c state).pos} {(ifVersoFn yes no' c state).pos}"
