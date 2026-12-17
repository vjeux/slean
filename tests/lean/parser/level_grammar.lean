import Lean
/-!
spec 023 FR62: Lean.Parser.Level's parsers generated from their definitions (slean-grammar) are
Lean's. Code outside the module reads the generated constants: their infos (first tokens,
tokens, kinds) and the syntax each one parses from an input are printed here, along with
declarations whose universe levels use every form.
-/
open Lean Parser

universe u v w
def a (α : Sort (max u v)) : Sort (max u v) := α
def b (α : Type (u+1)) : Type (u+1) := α
def c (α : Sort (imax u v)) := α
def d (α : Sort _) := α
def e (α : Sort (max (u+2) 3 w)) := α
#check @a
#check @c
#check @e

def info (p : Parser) : String :=
  let toks := (p.info.collectTokens []).mergeSort (· ≤ ·)
  let kinds := ((p.info.collectKinds {}).toList.map (fun (k, _) => toString k)).mergeSort (· ≤ ·)
  s!"{p.info.firstTokens.toStr} {toks} {kinds}"

#eval info Level.paren
#eval info Level.max
#eval info Level.imax
#eval info Level.hole
#eval info Level.num
#eval info Level.ident
#eval info Level.addLit
#eval info (levelParser 0)
#eval info (levelParser maxPrec)

def run (p : Parser) (input : String) : CoreM String := do
  let env ← getEnv
  let ictx := mkInputContext input "<input>"
  let s := p.fn.run ictx { env, options := {} } (getTokenTable env) (mkParserState input)
  if s.hasError then
    return s!"{repr input}: error at {s.pos}: {s.toErrorMsg ictx}"
  else
    return s!"{repr input}: {s.stxStack.back}"

#eval run Level.paren "(u)"
#eval run Level.max "max u (v+1) 2"
#eval run Level.imax "imax u v"
#eval run Level.hole "_"
#eval run Level.num "42"
#eval run Level.ident "u"
#eval run (levelParser 0) "max u v + 1"
#eval run Level.max "max"
#eval run Level.paren "(u"
