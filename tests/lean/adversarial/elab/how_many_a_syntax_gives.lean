import Lean
/-
`syntax` adds up how many nodes its parts leave, and puts `group` around what isn't one. How many a parser's alias leaves may be any
number, since whoever registers it says so. Here two of them are one more than 2^64 together, or 2^64 alone, which isn't one or none.
-/
open Lean Parser Elab Command Term

/-- What `ppSpace` and `colGt` say of themselves while `k` runs. -/
def saying (space col : Option Nat) (grouped : Bool) (k : CommandElabM Unit) : CommandElabM Unit := do
  let old ← parserAliases2infoRef.get
  for (n, sz) in [(`ppSpace, space), (`colGt, col)] do
    parserAliases2infoRef.modify (·.insert n { declName := n, stackSz? := sz, autoGroupArgs := grouped })
  try k finally parserAliases2infoRef.set old

/-- The descriptor that `syntax s : term` gets. -/
def descriptor (s : String) : CommandElabM MessageData := do
  match runParserCategory (← getEnv) `command s!"syntax {s} : term" with
  | .error e => return m!"{s}: {e}"
  | .ok stx =>
    let parts := stx.getArgs.filter fun a => a.isOfKind nullKind && a.getNumArgs > 0
    try
      let (d, lhs) ← liftTermElabM <| Term.toParserDescr (mkNullNode parts.back!.getArgs) `cat
      return m!"{s}: {d} {lhs}"
    catch e => return m!"{s}: {e.toMessageData}"

def sizes : List Nat := [0, 1, 2, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 65]

run_cmd do
  for a in sizes do
    -- (the two together are 2^64 + 1, or `a` where that's more)
    saying (some a) (some (2 ^ 64 + 1 - a)) false do
      for s in ["many(ppSpace)", "many(colGt ppSpace)", "many(colGt ppSpace str)", "many(ppSpace ppSpace)", "sepBy(ppSpace colGt, \",\")",
          "(ppSpace colGt)?", "(ppSpace str <|> colGt)", "group(ppSpace)"] do
        logInfo m!"{a}: {← descriptor s}"
  saying none none true do
    for s in ["many(ppSpace)", "many(ppSpace str)"] do logInfo (← descriptor s)
