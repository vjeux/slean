/- aé→𝔸 é→𝔸a →𝔸aé 𝔸aé→ -/
import Lean
/-!
spec 002 FR46: a part of a text (`Substring.Raw`) that a program made, its ends inside characters, past the text's end or the wrong way
round. Lean's `toString`, `trim`, `all`, `any` and `contains` each read such a part in a way of their own, and the last three print a
panic. slean's ports that read one by themselves say the same.
-/
open Lean Parser

def text := "aé→𝔸\n -- 𝔸b\n"

/-- Each part of `text`, some of them past its end. -/
def parts : List Substring.Raw := Id.run do
  let mut out := []
  for b in List.range (text.utf8ByteSize + 3) do
    for e in [0, 2, 5, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 1000] do
      out := ⟨text, ⟨b⟩, ⟨e⟩⟩ :: out
  return out.reverse

-- the formatter puts the comments before and after a token on lines of their own if a line ends beside them
#eval show CoreM Unit from do
  let none' : Substring.Raw := ⟨"", 0, 0⟩
  let shown (before after : Substring.Raw) : CoreM String := do
    let tk := Syntax.atom (.original before before.stopPos after after.startPos) "x"
    return (← PrettyPrinter.format (PrettyPrinter.Formatter.symbolNoAntiquot.formatter "x") tk).pretty
  for p in parts do
    IO.println s!"{p.startPos.byteIdx} {p.stopPos.byteIdx}: {repr (← shown p none')} {repr (← shown none' p)}"

/-- `t`, read by `f` from the byte `i` on after `prev`, where the lines are those of `file`. -/
def ask (f : ParserFn) (t file : String) (i : Nat) (prev : Syntax := .missing) : CoreM String := do
  let ic := { mkInputContext t "f" with fileMap := file.toFileMap }
  let s := f.run ic { env := ← getEnv, options := {} } {} ({ mkParserState t with pos := ⟨i⟩ }.pushSyntax prev)
  return s!"{s.pos.byteIdx} {s.errorMsg.map toString} {s.stxStack.size}"

-- the parser of Verso's doc comments, started at each byte, with its own lines and with others
#eval show CoreM Unit from do
  for t in ["", "a→b", "→", "* x", "> → y", "1. é", "𝔸b\n* é", "# é\n\n* é"] do
    for file in [t, "→→→→", "é\né\né"] do
      for i in List.range (t.utf8ByteSize + 2) do
        IO.println s!"{repr t} {repr file} {i}: {← ask (Doc.Parser.blockFn {}) t file i}"

-- whether a line ends after the token before
#eval show CoreM Unit from do
  for p in parts do
    let prev := Syntax.atom (.original "".toRawSubstring 0 p p.startPos) "x"
    IO.println s!"{p.startPos.byteIdx} {p.stopPos.byteIdx}: {checkTailLinebreak prev} {← ask (checkLinebreakBeforeFn "line break") text text 0 prev}"
