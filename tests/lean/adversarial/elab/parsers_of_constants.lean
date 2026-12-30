import Lean
/-!
What Lean makes of a parser's constant, asked by a program (spec 012 FR8): of a description each kind of which there is, one that names what isn't there or isn't of its kind, one that
names another parser's constant, a parser that isn't described, and a constant that's no parser, that has no code, or that isn't there.
-/
open Lean Parser Elab Command

/-- What `mkParserOfConstant` says of the constant `n`. -/
def says (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let cats := (parserExtension.getState env).categories
  let r ← try
      let (leading, p) ← (mkParserOfConstant cats n : ImportM _).run { env, opts := {} }
      pure s!"{leading} {(p.info.collectTokens []).length}"
    catch e => pure s!"error: {← e.toMessageData.toString}"
  logInfo m!"{n}: {r}"

def notAParser : Nat := 3
def «a b».«c.d» : Nat := 3
def descr : ParserDescr := .node `descr 1022 (.symbol "descr ")
def noAlias : ParserDescr := .node `noAlias 1022 (.const `thereIsNone)
def notConst : ParserDescr := .node `notConst 1022 (.const `many)
def notUnary : ParserDescr := .node `notUnary 1022 (.unary `andthen (.symbol "x"))
def notBinary : ParserDescr := .node `notBinary 1022 (.binary `many (.symbol "x") (.symbol "y"))
def noCategory : ParserDescr := .node `noCategory 1022 (.cat `thereIsNone 0)
def names : ParserDescr := .node `names 1022 (.parser `descr)
def namesNone : ParserDescr := .node `namesNone 1022 (.parser `thereIsNone)
def namesWrong : ParserDescr := .node `namesWrong 1022 (.parser `notAParser)
def trailing : TrailingParserDescr := .trailingNode `trailing 65 65 (.symbol " +++ ")
def namesTrailing : ParserDescr := .node `namesTrailing 1022 (.parser `trailing)
def itself : Parser := leading_parser "itself " >> ident
def behind : TrailingParser := trailing_parser " behind " >> ident
axiom ax : ParserDescr
noncomputable def nc : ParserDescr := ax
run_cmd for n in [`notAParser, `«a b».«c.d», `descr, `noAlias, `notConst, `notUnary, `notBinary, `noCategory, `names, `namesNone, `namesWrong, `trailing,
  `namesTrailing, `itself, `behind, `ax, `nc, `thereIsNone, `«there is».none, .anonymous, .num `x 3] do says n
@[command_parser] def bad : ParserDescr := .node `bad 1022 (.const `thereIsNone)
@[command_parser] def bad2 : Nat := 2
