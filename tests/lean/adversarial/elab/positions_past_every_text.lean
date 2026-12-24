module
public meta import Lean
import all Lean.Parser.Basic
import all Lean.DocString.Parser
import all Lake.Toml.Grammar
import all Lake.Toml.ParserUtil
open Lean Parser Doc.Parser

/-! spec 002 FR35: where each parser ends, what it leaves on the stack and what it says, from a position in the text, at its end,
and past every text: up to 2^63 and from there on, where a position isn't a machine word any more. -/

set_option maxRecDepth 10000

meta partial def says (s : Syntax) : List String :=
  let sub (s : Substring.Raw) := s!"{s.startPos}-{s.stopPos}"
  let info : SourceInfo → String
    | .original l p t e => s!"{sub l},{p},{sub t},{e}"
    | .synthetic p e c => s!"{p}:{e}:{c}"
    | .none => ""
  match s with
  | .node i k as => s!"{k}[{info i}" :: (as.toList.map says).flatten ++ ["]"]
  | .atom i v => [s!"{repr v}[{info i}]"]
  | .ident i r v _ => [s!"{v}[{info i} {sub r}]"]
  | .missing => ["-"]

meta def no : ParserFn := fun _ s => s.setError { unexpected := "no" }
meta def yes : ParserFn := fun _ s => s.pushSyntax .missing
/-- goes to the fourth place, and says so with a node -/
meta def on : ParserFn := fun _ s => (s.pushSyntax .missing).setPos ⟨3⟩
meta def fail : ParserFn := fun c s => no c (on c s)

meta def far : List Nat := [2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
/-- For the parsers that take a part of the text: official Lean 4.33 gives back the text itself where a place isn't a machine word,
doesn't count that, and crashes later. (slean gives the part that the definition does: spec 010 FR11.) -/
meta def parts : List Nat := if Lean.version.minor ≤ 33 then far.take 2 else far

/-- What `p` does from each place of each text. (Where a line's beginning is asked for past the text, Lean's `atBol` panics, and a
panic's backtrace takes it half a second: for those there are few places.) -/
meta def ask (name : String) (p : ParserFn) (texts : List String := ["", "a b", "\"x", "/- c -/ 0x1f."])
    (places := far) : Elab.Command.CommandElabM Unit := do
  let mut said := #[]
  for text in texts do
    for at_ in [0, 1, text.utf8ByteSize] ++ places do
      let env ← getEnv
      let s := p.run (mkInputContext text "<x>") { env, options := {} } (getTokenTable env) ((mkParserState text).setPos ⟨at_⟩)
      let left := (s.stxStack.extract 0 s.stxStack.size).toList.map says
      said := said.push s!"{name} {repr text} {at_}: {s.pos} {s.errorMsg.map toString} {left} {s.recoveredErrors.map fun (p, _, e) => (p, toString e)}"
  IO.println ("\n".intercalate said.toList)

run_cmd ask "atomic" (atomicFn no); ask "atomic, gone on" (atomicFn fail)
run_cmd ask "optional" (optionalFn no); ask "optional, gone on" (optionalFn fail); ask "optional, right" (optionalFn on)
run_cmd ask "lookahead" (lookaheadFn on); ask "not followed" (notFollowedByFn no "x"); ask "not followed, wrong" (notFollowedByFn on "x")
run_cmd ask "many" (manyFn no); ask "many, gone on" (manyFn fail); ask "many, nothing read" (manyFn yes); ask "many1" (many1Fn no)
run_cmd ask "sepBy" (sepByFn false no no); ask "sepBy, one" (sepByFn true on no); ask "sepBy1" (sepBy1Fn false on fail)
run_cmd ask "or" (orelseFn no on); ask "or, neither" (orelseFn no no); ask "or, gone on" (orelseFn fail on)
run_cmd ask "recover" (recoverFn no fun _ => on); ask "recover, back" (recoverFn fail fun r _ s => s.setPos r.initialPos)
run_cmd ask "error at" (fun _ s => s.mkErrorAt "x" s.pos); ask "unexpected at" (fun _ s => s.mkUnexpectedErrorAt "x" s.pos)
run_cmd ask "token error" (fun c s => (yes c s).mkUnexpectedTokenError "x" s.pos)
run_cmd ask "whitespace" whitespace; ask "raw" (rawFn on true) (places := parts); ask "raw, nothing" (rawFn yes) (places := parts); ask "token" (tokenFn []); ask "ident" identFn
run_cmd ask "raw ident" rawIdentFn; ask "number" (numberFnAux); ask "string" (fun c s => strLitFnAux s.pos true c s); ask "char" (fun c s => charLitFnAux s.pos c s)
run_cmd ask "raw string" (fun c s => rawStrLitFnAux s.pos c s); ask "node token" (fun c s => mkNodeToken `x s.pos true c s) (places := parts)
run_cmd unless Lean.version.minor ≤ 33 do ask "string's start" (strLitFnAux ⟨2 ^ 64⟩)
run_cmd ask "field" fieldIdxFn; ask "hex" hexDigitFn; ask "while" (takeWhileFn fun _ => true); ask "until" (takeUntilFn fun _ => false)
run_cmd ask "comment" (finishCommentBlock true 1); ask "peek" fun c s => (peekToken c s).1
run_cmd ask "interpolated" (interpolatedStrFn on)
run_cmd ask "longest match" fun c s => longestMatchFn none [({ fn := no }, 0), ({ fn := on }, 0), ({ fn := yes }, 1)] c s

/-- A parser by its name since Lean 4.36, or by the one that it had before. -/
macro a:term " or " b:term : term => `((by first | exact $a | exact $b : ParserFn))
meta def askDoc (name : String) (p : ParserFn) :=
  ask name p ["", "a b", "# x\n", "```\nab\n```\n", ":::x\nab\n:::\n", "*a* `b`", "1. a\n* b", "{a}[b]", "[a]: b\n"]

run_cmd askDoc "code" (codeBlockFn {} or codeBlock {}); askDoc "directive" (directiveFn {} or directive {}); askDoc "paragraph" (paraFn {} or para {})
run_cmd askDoc "unordered" (unorderedListFn {} or unorderedList {}); askDoc "ordered" (orderedListFn {} or orderedList {})
run_cmd askDoc "quote" (blockquoteFn {} or blockquote {}); askDoc "command" (blockCommandFn {} or block_command {})
run_cmd askDoc "inline" (inlineFn {} or inline {}); askDoc "emph" (emphFn {} or emph {}); askDoc "inline code" (codeFn {} or code)
run_cmd askDoc "role" (roleFn {} or role {}); askDoc "text" (textFn {} or text)
run_cmd askDoc "arguments" (nameAndArgsFn or nameAndArgs); askDoc "value" (valFn or val); askDoc "string" (strFn "ab"); askDoc "indented" (checkIndent 1 or guardMinColumn 1)
run_cmd askDoc "atomic" (atomicFn' no or fakeAtomHere "x"); askDoc "in the order" (atLeastFn 1 no); askDoc "at most" (atMostFn 1 no "x")
run_cmd askDoc "line's end" (lineTailWsFn or blankLine)

meta def askBlock (name : String) (p : ParserFn) (text : String) := ask name p ["", text] [2 ^ 64]

run_cmd askBlock "blocks" (blocksFn {} or blocks {}) "a\n\n* b\n"; askBlock "document" (documentFn {} or document {}) "# x\n\na\n"
run_cmd askBlock "header" (headerFn {} or header {}) "# x\n"; askBlock "metadata" (metadataBlockFn {} or metadataBlock {}) "%%%\nx\n%%%\n"
run_cmd askBlock "link" (linkRefFn {} or linkRef {}) "[a]: b\n"; askBlock "footnote" (footnoteRefFn {} or footnoteRef {}) "[^a]: b\n"
run_cmd askBlock "beginning of a line" (bol {}) " a"

meta def askToml (name : String) (p : ParserFn) (places := far) :=
  ask name p ["", "0", "1", "12:30", "2020-01-01 1", "\"a", "'''a", "0x1", "inf", "-1.5e3", "a.b"] places

open Lake.Toml
run_cmd askToml "numeral" numeralFn; askToml "basic" basicStringFn; askToml "literal" literalStringFn; askToml "ml basic" mlBasicStringFn; askToml "ml literal" mlLiteralStringFn
run_cmd askToml "date" dateTimeFn; askToml "time" (timeFn true); askToml "key" unquotedKeyFn; askToml "ws" wsFn; askToml "newline" newlineFn; askToml "str" (strFn "ab" [])
run_cmd askToml "optional" (optFn no); askToml "atom" (atomFn yes wsFn) parts; askToml "lit" (litFn `x yes wsFn) parts
run_cmd askToml "tail" (fun c s => decNumberTailAuxFn s.pos '.' s.pos c s) parts; askToml "offset" (fun c s => timeTailFn.timeOffsetFn true 'Z' s.pos c s)
