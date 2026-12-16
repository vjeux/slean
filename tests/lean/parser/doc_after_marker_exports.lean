import Lean
/-!
spec 040 FR33: `Lean.Doc.Parser.afterMarker` and its lambdas are reached by name from code Lean
exports for inlining (`metadataBlockFn.closer`'s `_lam_3` calls `afterMarker._lam_1`), so slean
provides their symbols. Each runs here through `evalConst` (its native symbol), against the
reference.
-/
open Lean Parser

def privName (mod : Name) (n : Name) : Name :=
  n.components.foldl (fun acc c => acc ++ c) (Name.mkNum (`_private ++ mod) 0)

def afterMarkerName : Name := privName `Lean.DocString.Parser `Lean.Doc.Parser.afterMarker

def runFn (p : ParserFn) (input : String) : CoreM String := do
  let env ← getEnv
  let ictx := mkInputContext input "<test>"
  let s := p.run ictx { env, options := {} } (getTokenTable env) (mkParserState input)
  let stk := s.stxStack.toSubarray.toArray.map (·.formatStx (some 3))
  if s.hasError then return s!"error at {s.pos}: {s.toErrorMsg ictx} {stk}"
  else return s!"ok at {s.pos}: {stk}"

unsafe def afterMarker' : CoreM (ParserFn → ParserFn → ParserFn → ParserFn) :=
  evalConst _ afterMarkerName
unsafe def lam (i : Nat) : CoreM (ParserFn → ParserFn → ParserFn) :=
  evalConst _ (afterMarkerName ++ Name.mkSimple s!"_lam_{i}")
unsafe def lam0 : CoreM (ParserFn → ParserFn) :=
  evalConst _ (afterMarkerName ++ `_lam_0)

def marker : ParserFn := chFn '>'
def ws : ParserFn := Lean.Doc.Parser.lineTailWsFn

#eval show CoreM Unit from do
  let am ← unsafe afterMarker'
  IO.println (← runFn (am marker ws identFn) ">   abc def")
  IO.println (← runFn (am marker ws identFn) "<abc")
  IO.println (← runFn (am marker ws identFn) ">  \n  abc")
  IO.println (← runFn (am marker ws (chFn 'z')) "> abc")
  IO.println (← runFn ((← unsafe lam0) identFn) "abc")
  IO.println (← runFn ((← unsafe lam 1) marker identFn) ">abc")
  IO.println (← runFn ((← unsafe lam 1) marker identFn) "abc")
  IO.println (← runFn ((← unsafe lam 2) ws identFn) "   abc")
  IO.println (← runFn ((← unsafe lam 2) ws (chFn 'q')) "  abc")
