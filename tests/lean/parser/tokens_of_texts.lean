import Lean
/-! Where a token of Lean's text ends, and what is wrong with it and where: every function of the parser that reads comments,
white space, strings, characters and names, and those of the reader of imports, on every text of up to four pieces and with the
end of the input before the end of the text. slean has them once, over the text alone (`slean_base::lean_text`). A line has the
hash of all the answers for the texts that start with one piece; the texts at the end are in full. -/
open Lean Parser

def pieces : Array String :=
  #["\"", "'", "\\", "«", "»", "r", "#", "/-", "-/", "--", "\n", "\t", "\r", " ", "é", "`", ".", "x4", "u03b1", "!", "0", "-", "/"]

/-- What `p` makes of `s` up to `stop`, from `start` on. -/
def asked (env : Environment) (p : ParserFn) (s : String) (start stop : Nat) : String :=
  let c := mkInputContext s "" (normalizeLineEndings := false)
  let c := if h : (⟨stop⟩ : String.Pos.Raw) ≤ c.inputString.rawEndPos then { c with endPos := ⟨stop⟩, endPos_valid := h } else c
  let st := p.run c { env, options := {} } {} { mkParserState s with pos := ⟨start⟩ }
  s!"{st.pos} {st.stxStack.size} {st.errorMsg.map toString} {if st.stxStack.isEmpty then "" else toString st.stxStack.back}"

def functions (env : Environment) : List (String × (String → Nat → String)) :=
  let of (name : String) (p : ParserFn) (start := 0) := (name, fun s stop => asked env p s start stop)
  [of "whitespace" whitespace, of "comment" (finishCommentBlock true 1), of "comment, 2" (finishCommentBlock false 2),
    of "comment, 0" (finishCommentBlock false 0),
    of "hex digit" hexDigitFn, of "gap" (stringGapFn false), of "gap, line ended" (stringGapFn true),
    of "escape" quotedCharFn, of "escape in a string" quotedStringFn, of "escape, only {" (quotedCharCoreFn (· == '{') true),
    of "character" (charLitFnAux 0), of "string" (strLitFnAux 0), of "string without space" (strLitFnAux 0 false),
    of "raw string" (rawStrLitFnAux 0), of "name" (identFnAux 0 none .anonymous), of "raw name" (rawIdentFn (includeWhitespace := false)),
    of "token" (tokenFn []), of "token, from 1" (tokenFn []) (start := 1),
    of "raw string starts" (fun c s => if isRawStrLitStart c s.pos then s.mkError "yes" else s),
    of "name goes on" (fun c s => if isIdCont c s then s.mkError "yes" else s)]

def imports : List (String × (ParseImports.Parser)) :=
  [("whitespace", ParseImports.whitespace), ("comment", ParseImports.finishCommentBlock 1), ("comment, 0", ParseImports.finishCommentBlock 0),
    ("module", ParseImports.moduleIdent)]

/-- The texts of up to `n` pieces that start with `s`. -/
partial def eachText (n : Nat) (s : String) (f : String → StateM UInt64 Unit) : StateM UInt64 Unit := do
  f s
  if n > 1 then for p in pieces do eachText (n - 1) (s ++ p) f

def answersOn (env : Environment) (first : String) : UInt64 := Id.run do
  let functions := functions env
  let ((), h) ← StateT.run (s := 7) <| eachText 3 first fun s => do
    for (_, f) in functions do
      modify (mixHash · (hash (f s s.utf8ByteSize)))
    for stop in [1 : s.utf8ByteSize] do
      if String.Pos.Raw.isValid s ⟨stop⟩ then for (_, f) in functions do modify (mixHash · (hash (f s stop)))
    for (_, p) in imports do
      let st := p s { pos := 0 }
      modify (mixHash · (hash s!"{st.pos} {st.error?} {st.imports.map (·.module)}"))
    modify (mixHash · (hash (Syntax.decodeStrLit s)))
    modify (mixHash · (hash ((Syntax.decodeCharLit s).map Char.toNat)))
    modify (mixHash · (hash ((Syntax.decodeQuotedChar s ⟨1⟩).map fun (c, i) => (c.toNat, i.byteIdx))))
    modify (mixHash · (hash ((Syntax.decodeStringGap s ⟨1⟩).map (·.byteIdx))))
  return h

#eval show CoreM Unit from do
  let env ← getEnv
  for p in pieces do IO.println s!"{repr p}: {answersOn env p}"

#eval show CoreM Unit from do
  let env ← getEnv
  for s in ["a.«b c».d -- e\n/- f /- g -/ -/ h", "\"a\\x41\\u03b1\\\n  b\" c", "\"a\\\n\n\"", "\"a\\ b\"", "\"\\x4\"", "\"a", "'ab'", "'\\''",
      "r##\"a\"#\"## b", "r##\"a\"#", "«a", "a.", "a.«", "/- a", "/-- a -/", "/-/ -/", "/-", "-- a", "\t", "a\r\n", "'", "''", "`a.«b» c", "`", "0x"] do
    IO.println s!"{repr s}"
    for (name, f) in functions env do IO.println s!"  {name}: {f s s.utf8ByteSize}"
    for (name, p) in imports do
      let st := p s { pos := 0 }
      IO.println s!"  {name} (imports): {st.pos} {st.error?} {st.imports.map (·.module)}"
