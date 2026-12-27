import Lean

/-!
`evalConst` of a function that didn't compile throws an exception without words, since its error has been said already, and so do all that
go by it: a suggestion for `try?`, a parser's formatter and parenthesizer, a node kind without either. (`try?` and the two of a parser said
"(interpreter) unknown declaration '…'" here.) Nothing compiles in these that needs a copy of another function.
-/

open Lean Meta Elab PrettyPrinter

-- A suggestion for `try?`.
set_option compiler.maxRecSpecialize 0 in
@[try_suggestion] def suggest (_ : MVarId) (_ : Try.Info) : MetaM (Array (TSyntax `tactic)) := do
  let xs ← [1, 2].mapM fun x => do return x + 1
  if xs.length > 5 then return #[← `(tactic| rfl)] else return #[]
opaque P : Prop
example : P := by try?

-- The formatter and the parenthesizer of a parser.
def fooParser : Parser.Parser := Parser.node `foo (Parser.symbol "foo!")
set_option compiler.maxRecSpecialize 0 in
@[combinator_formatter fooParser] def fooParser.formatter : Formatter := do
  let xs ← [1, 2].mapM fun x => do Formatter.push s!"{x}"; return x
  if xs.length > 5 then throwError "never"
set_option compiler.maxRecSpecialize 0 in
@[combinator_parenthesizer fooParser] def fooParser.parenthesizer : Parenthesizer := do
  let xs ← [1, 2].mapM fun x => do return x
  if xs.length > 5 then throwError "never"
run_meta do
  try
    let _ ← unsafe combinatorFormatterAttribute.runDeclFor (α := Formatter) ``fooParser
    logInfo "there"
  catch e => logInfo m!"formatter: {e.toMessageData}"
run_meta do
  try
    let _ ← unsafe combinatorParenthesizerAttribute.runDeclFor (α := Parenthesizer) ``fooParser
    logInfo "there"
  catch e => logInfo m!"parenthesizer: {e.toMessageData}"

-- A parser's description, by its node kind.
set_option compiler.maxRecSpecialize 0 in
def described : ParserDescr :=
  .node `described 1000 (.symbol ((["a", "b"].map fun s => s ++ "!").foldl (· ++ ·) ""))
run_meta do
  try
    let _ ← unsafe runForNodeKind formatterAttribute ``described fun _ => return (pure () : Formatter)
    logInfo "there"
  catch e => logInfo m!"node kind: {e.toMessageData}"

-- `evalConst` itself, one that checks the type, and one of a name that nobody declared.
set_option compiler.maxRecSpecialize 0 in
def number : Nat := ([1, 2].map (· + 1)).foldl (· + ·) 0
run_meta do
  try logInfo m!"{← unsafe evalConst Nat ``number}" catch e => logInfo m!"value: {e.toMessageData}"
run_meta do
  try logInfo m!"{← unsafe evalConstCheck Nat ``Nat ``number}" catch e => logInfo m!"checked: {e.toMessageData}"
run_meta do
  try logInfo m!"{← unsafe evalConst Nat `notThere}" catch e => logInfo m!"nobody's: {e.toMessageData}"
#eval show MetaM Unit from do discard <| unsafe evalConst Nat ``number

-- What does compile is evaluated.
def eight : Nat := 8
run_meta do logInfo m!"{← unsafe evalConst Nat ``eight} {← unsafe evalConstCheck Nat ``Nat ``eight}"
run_meta do
  try discard <| unsafe evalConstCheck String ``String ``eight catch e => logInfo m!"type: {e.toMessageData}"
