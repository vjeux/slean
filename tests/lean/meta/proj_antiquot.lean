import Lean
open Lean

/-! A projection whose field is an antiquotation (`$(u).$(f)`), parsed inside a term quotation:
`Term.proj`'s `fieldIdx <|> rawIdent` gives a `choice` of both antiquotations (orelseFnCore's
merge), against Lean. -/

#eval show CoreM Unit from do
  let env ← getEnv
  for s in ["`($(u).$(f))", "`($(u).$f)", "`($u.$(f) x)", "`(x.$(f))", "`(x.1)", "`($(u).2)"] do
    match Parser.runParserCategory env `term s with
    | .ok stx => IO.println s!"{stx}"
    | .error e => IO.println s!"error: {e}"
