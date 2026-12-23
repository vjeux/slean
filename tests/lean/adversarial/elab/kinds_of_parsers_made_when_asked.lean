-- check-output
import Lean
/-!
Adversarial elaborator test (spec 006 FR16, spec 023 FR90, spec 003 FR16): a parser whose syntax kinds
are those of parsers it makes when it is asked for them, each freed before the next is made. Every kind
is registered: slean registered 1 of the 100, taking each parser for the one before it, made at
the same address, and a macro for one of them was refused ("invalid syntax node kind").
-/
open Lean Parser

namespace KindsOfParsersMadeWhenAsked

def kind (i : Nat) : Name := .mkSimple s!"kindOfPart{i}"

/-- `node kind_i "xyzzy"` inside another node, a parser of its own at every call. -/
@[noinline] def part (i : Nat) : Parser := node `kindOfOuter (node (kind i) (symbol "xyzzy"))

/-- A parser whose syntax kinds are those of 100 parsers, each made when it is asked for them. -/
def parts : Parser where
  info := { collectKinds := fun s => (List.range 100).foldl (init := s) fun s i => (part i).info.collectKinds s }
  fn := (symbol "xyzzy").fn

@[combinator_formatter parts] def parts.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer parts] def parts.parenthesizer : PrettyPrinter.Parenthesizer := pure ()
attribute [term_parser] parts

#eval show CoreM Unit from do
  let env ← getEnv
  let missing := (List.range 100).filter fun i => !isValidSyntaxNodeKind env (kind i)
  IO.println s!"{missing.length} of 100 syntax kinds not registered"

@[macro kindOfPart7] def expand : Macro := fun _ => Macro.throwUnsupported

end KindsOfParsersMadeWhenAsked
