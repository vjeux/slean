import Lean
/-!
spec 017 FR83: whoever evaluates a constant of a module's asks first whether its type is a constant of a certain name, as an import does of each parser, macro and simproc. Asked here of what is imported, and of the file's own, of
each kind that there is, by each of the three functions that do so: a constant with that type, with another one, whose type is no constant, and of a name that nobody has.
-/
open Lean Meta Elab Command Parser

def aParser : Parser := leading_parser "itself " >> ident
def behind : TrailingParser := trailing_parser " behind " >> ident
def descr : ParserDescr := .node `descr 1022 (.symbol "descr ")
def trailing : TrailingParserDescr := .trailingNode `trailing 65 65 (.symbol " +++ ")
def aSimproc : Simp.Simproc := fun _ => return .continue
def aDSimproc : Simp.DSimproc := fun _ => return .continue
def aNumber : Nat := 3

def names : List Name := [
  -- the file's own
  ``aParser, ``behind, ``descr, ``trailing, ``aSimproc, ``aDSimproc, ``aNumber,
  -- a parser, one that goes on behind a term, and what describes one of each kind
  ``Lean.Parser.Term.paren, ``Lean.Parser.Term.app, ``Lean.Parser.Tactic.simp, `«term_+_»,
  -- something else: a constant of a type that's a constant, a function, a type, a theorem, a constructor, a recursor
  ``Lean.maxRecDepthErrorMessage, ``Nat.add, ``Nat, ``Nat.add_comm, ``Nat.zero, ``Nat.rec, ``Lean.Parser.Parser,
  -- one of each kind of a simproc, and a macro
  ``Nat.reduceAdd, ``dreduceIte, ``reduceIte,
  -- a private name's, and nobody's
  `Nat.add.none, `none, .anonymous, .num `Nat 3, mkPrivateNameCore `Init.Prelude `Nat.add]

/-- What `x` says, or its error. -/
def says {α} (x : ImportM α) (f : α → String) : CommandElabM String := do
  try return f (← (x.run { env := ← getEnv, opts := {} } : IO α)) catch e => e.toMessageData.toString

run_cmd do
  let cats := (parserExtension.getState (← getEnv)).categories
  for n in names do
    let p ← says (mkParserOfConstant cats n) fun (leading, p) => s!"{leading}, {(p.info.collectTokens []).length} tokens"
    let s ← says (Simp.getSimprocFromDecl n) fun | .inl _ => "a simproc" | .inr _ => "a dsimproc"
    logInfo m!"{n}: {p}; {s}"

/-- By its type's name: whether that's believed. -/
unsafe def checks (n type : Name) : CommandElabM String := do
  match (← getEnv).evalConstCheck Nat {} type n with
  | .ok _ => return "yes"
  | .error e => return e

#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in names do
    -- (the type's own name, one of another constant, and nobody's)
    let own := (env.find? n).map (·.type) |>.map fun | .const c _ => c | _ => `noConstant
    let types := [own.getD `none, ``Nat, ``String, .anonymous]
    logInfo m!"{n}: {← types.mapM fun t => unsafe checks n t}"
