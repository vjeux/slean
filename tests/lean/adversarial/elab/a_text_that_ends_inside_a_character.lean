import Lean
/-!
Lean's functions that read a text, each from every start to every end of it, an end inside a character too: where they stop and what they say. A comment
that isn't closed is reported behind the character that the end lies in. (specs/002-port-structure/spec.md, FR36)
-/
open Lean Parser

def at? (s : String) (from_ to : Nat) (toks : TokenTable) (env : Environment) (f : ParserFn) : String :=
  if h : (⟨to⟩ : String.Pos.Raw) ≤ s.rawEndPos then
    let c : InputContext := { inputString := s, fileName := "", fileMap := default, endPos := ⟨to⟩, endPos_valid := h }
    let r := f.run c { env, options := {} } toks { (mkParserState s) with pos := ⟨from_⟩ }
    s!"{r.pos.byteIdx}{(r.errorMsg.map fun e => s!"!{(toString e).take 9}").getD ""}/{r.stxStack.size}"
  else "-"

def texts : List String :=
  ["a∀b", "é-/x", "-😀/", "/-é-/ ∀", "-- ∀\n😀", " \n∀ -", "\"é\\n😀\"", "'😀'", "r#\"é\"#∀", "0x1é", "1.5e∀", "«é.a».b∀", "`a.é1 ", "//- -/-/ é", "\\u00e9😀"]

def functions : List (String × ParserFn) :=
  [("comment", finishCommentBlock (pushMissingOnError := true) 1), ("comment 2", finishCommentBlock (pushMissingOnError := false) 2), ("whitespace", whitespace),
   ("takeUntil", takeUntilFn (· == '/')), ("takeWhile", takeWhileFn (· != '/')), ("satisfy", satisfyFn (· == 'é')), ("hexDigit", hexDigitFn), ("quoted", quotedCharFn),
   ("string", strLitFnAux 0), ("raw string", rawStrLitFnAux 0), ("char", charLitFnAux 0), ("binary", binNumberFn 0 false), ("octal", octalNumberFn 0 false), ("hex", hexNumberFn 0 false),
   ("decimal", decimalNumberFn 0 false), ("number", numberFnAux), ("ident", identFnAux 0 none .anonymous), ("token", tokenFn []), ("raw", rawFn whitespace),
   ("verso", Command.versoCommentBodyFn), ("body", Command.commentBody.fn), ("field", fieldIdxFn), ("hygiene", hygieneInfoFn)]

run_meta do
  let env ← getEnv
  let toks := getTokenTable env
  for (n, f) in functions do
    for s in texts do
      let mut l := ""
      for from_ in [0:s.utf8ByteSize + 1] do
        for to in [from_:s.utf8ByteSize + 1] do l := l ++ " " ++ at? s from_ to toks env f
      IO.println s!"{n} {repr s}:{l}"
