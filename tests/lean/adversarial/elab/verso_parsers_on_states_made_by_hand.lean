-- min-lean: 4.36.0 (its parser of docstrings is another one; doc_parsers_on_states_made_by_hand.lean has the one before)
module
import Lean
import all Lean.DocString.Parser
import all Lean.Parser.Types
import all Lean.Parser.Term
open Lean Parser Doc.Parser

/-! spec 002 FR36: the parsers of a docstring, on states that only a program makes: a stack that hides more elements than it has (`drop`),
a file map of another text, a position past the text or inside a letter. Each line says what a parser leaves: how many elements and which
(`n*_` for `n` times `missing`), the position, and the error. -/

def context (env : Environment) (s : String) (m : FileMap) : ParserContext :=
  { inputString := s, fileName := "", fileMap := m, endPos := s.rawEndPos, endPos_valid := by simp
    env, options := {}, prec := 0, tokens := getTokenTable env }
def state (raw : Array Syntax) (drop p : Nat) : ParserState := { stxStack := { raw, drop }, pos := ⟨p⟩, cache := { tokenCache := {}, parserCache := {} } }

def oneLine (x : Syntax) : String := (format x).pretty (width := 100000)
def shown (xs : Array Syntax) : String := Id.run do
  let mut (out, n) := ("", 0)
  for x in xs do
    if x.isMissing then n := n + 1
    else
      if n > 0 then out := out ++ s!" {n}*_"
      (out, n) := (out ++ " " ++ oneLine x, 0)
  return if n > 0 then out ++ s!" {n}*_" else out
def left (env : Environment) (f : ParserFn) (t : String) (m : FileMap) (s : ParserState) : String :=
  let s := f (context env t m) s
  let errors := s.recoveredErrors.map fun (p, st, e) => s!"{p} {st.raw.size} {e}"
  s!"{s.stxStack.raw.size}{shown s.stxStack.raw} at {s.pos}: {match s.errorMsg with | some e => toString e | none => "-"} {errors}"

def stacks : List (Array Syntax × Nat) :=
  let a := mkIdent `a
  let colon := Syntax.atom (.original "".toRawSubstring ⟨0⟩ "".toRawSubstring ⟨3⟩) ":::"
  let three := Syntax.mkLit `column "3" (.synthetic ⟨0⟩ ⟨0⟩)
  [(#[], 0), (#[], 1), (#[], 2), (#[], 9), (#[], 2 ^ 64), (#[a], 1), (#[a], 3), (#[.missing, .missing], 4), (#[colon], 3), (#[colon, a, a, a], 5), (#[three, a], 3), (#[a, three], 4)]
def parsers (b : BlockCtxt) : List (String × ParserFn × List String) := [
  ("ul?", lookaheadUnorderedListMarker fun _ => skipFn, ["* a", "a * b", "a\n* b", "+", "-x"]),
  ("ol?", lookaheadOrderedListMarker fun _ _ => skipFn, ["1. a", "a 1) b", "a\n1) b", "1", "x"]),
  ("openers", onlyBlockOpeners, ["a * b", "* 1. > a"]),
  ("arg", argFn, ["", "a", "+a", "+ a", "-b", "x:=1", "x := \"s\"", "(x := 1)", "(x := 1", "(x = 1)", "( := 2)", "é"]),
  ("args", argsFn, ["a b", "+a (x := 1) 3"]),
  ("math", mathFn, ["$`x`", "$$`x`", "$x", "$$", "$`x"]),
  ("image", imageFn, ["![a](b)", "![a][b]", "![a", "!a", "![a]"]),
  ("link", linkFn {}, ["[a](b)", "[a][b]", "[^a]", "[a", "[a](b"]),
  ("footnote", footnoteFn {}, ["[^a]", "[^a", "[^]", "[a]"]),
  ("role", roleFn {}, ["{a}[b]", "{a b}*c*", "{a", "{}", "{a}"]),
  ("textLine", textLineFn, ["a *b* _c_ `d` $`e`", "a\nb", "**a*"]),
  ("header", headerFn b, ["# a", "## a", "#", "a # b", "#\n"]),
  ("code", codeBlockFn b, ["```\na\n```", "```lean +a\n  a\n b\n```\n", "````\n```\n````", "```\na", "``` 1:2\n```", "a ```\n```", "  ```\n  a\n ```"]),
  ("directive", directiveFn b, [":::a\nb\n:::", "::::a\n:::b\nc\n:::\n::::", ":::a\nb", ":::a\nb\n::::", ":::\nb\n:::", "::a", " :::a\n b\n:::", ":::a\nb\n  :::", ":::a (x := 1)\n\n* c\n\n:::\n"]),
  ("ul", unorderedListFn b, ["* a\n* b", "* a\n\n  b\n+ c", "a\n* b"]),
  ("ol", orderedListFn b, ["1. a\n2. b", "1) a", "a\n1. b"]),
  ("dl", definitionListFn b, [": a\n\n  b", ": a", "x : a"]),
  ("quote", blockquoteFn b, ["> a\n> b", ">", "a > b"]),
  ("linkRef", linkRefFn b, ["[a]: b", "[a]:", "[^a]: b", "[a] b"]),
  ("footnoteRef", footnoteRefFn b, ["[^a]: b", "[^a]:", "[a]: b"]),
  ("command", blockCommandFn b, ["{a}", "{a b}\n", "{a", "{a} b"]),
  ("metadata", metadataBlockFn b, ["%%%\na := 1\n%%%", "%%%\n%%%\n", "%%%", " %%%\n%%%"]),
  ("block", blockFn b, ["a", "* a", ":::a\n:::", "| a"]),
  ("document", documentFn b, ["# a\n\nb *c*\n\n* d\n\n1. e\n\n```\nf\n```\n", "a\n\n:::b\nc\n:::"]),
  ("verso", Command.versoCommentBodyFn, [" a -/", " a *b* -/", " # a\n\n:::b\nc\n:::\n-/", " a"])]

#eval show CoreM Unit from do
  let env ← getEnv
  for (name, f, texts) in parsers {} do
    for t in texts do
      for (raw, drop) in stacks do IO.println s!"{name} {repr t} {raw.size} hides {drop}: {left env f t (.ofString t) (state raw drop 0)}"
#eval show CoreM Unit from do
  let env ← getEnv
  let listed : BlockCtxt := { maxDirective := some 4, baseColumn := 1 }
  for (name, f, texts) in parsers listed do
    for t in texts do
      for (map, m) in [("own", FileMap.ofString t), ("a line at 100", { source := "", positions := #[⟨100⟩] }), ("a line at 1", { source := "é", positions := #[⟨1⟩] }), ("no line", { source := "", positions := #[] }),
          ("another text", FileMap.ofString "é\n\nabc\n")] do
        for p in [0, 1, 2, t.utf8ByteSize, t.utf8ByteSize + 1, 2 ^ 64] do
          IO.println s!"{name} {repr t} from {p}, {map}: {left env f t m (state #[] 0 p)}"
