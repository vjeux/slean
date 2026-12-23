import Lean
open Lean Elab Meta
/-! spec 010 FR11 (#46): what reads a doc comment's text, on syntax made by hand. Until Lean 4.35 the text has the comment's
end in it, and each of these takes two bytes off; where the cut runs through a character, `extract` goes to the end of the text. From 4.36 on they look for
a node with the text in it. Both forms here, so that each version meets its own and the other one. -/

def texts : List String :=
  ["", "a", "-/", "ab", " doc -/", "é", "aé", "éa", "€", "a€", "€a", "€€", "€-/", "𝔸", "a𝔸", "𝔸a", "𝔸aa", "𝔸-/", "\x00", "\x00é", "é\x00", "\x00\x00-/",
    "e\u0301", "\n€\n"]

def forms (text : String) : List (String × Syntax) :=
  let atom := Syntax.atom .none text
  [("an atom", atom), ("a comment's body", .node .none `Lean.Parser.Command.commentBody #[atom, .atom .none "-/"]),
    ("Verso's", .node .none `Lean.Parser.Command.versoCommentBody #[atom, .atom .none "-/"]), ("a node", .node .none `x #[atom]),
    ("nothing", .missing)]

def comment (body : Syntax) : TSyntax `Lean.Parser.Command.docComment :=
  ⟨.node .none `Lean.Parser.Command.docComment #[.atom .none "/--", body]⟩

def said (k : MetaM String) : MetaM String :=
  try return repr (← k) |>.pretty catch ex => return s!"throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"

run_meta do
  for text in texts do
    IO.println s!"{repr text}, {text.utf8ByteSize} bytes"
    for (form, body) in forms text do
      let doc := comment body
      let read := doc.getDocString
      let one ← said (getDocStringText doc)
      let two ← said do return (← expandOptDocComment? (mkNullNode #[doc])).getD "none"
      IO.println s!"  {form}: {repr read} ({read.utf8ByteSize}); {one}; {two}"

/-! The text of the module's docs, by that command's own elaborator. -/
run_meta do
  let env ← getEnv
  let ctx : Command.Context := { fileName := "f", fileMap := .ofString "some text", snap? := none, cancelTk? := none }
  for text in texts do
    for (form, body) in (forms text).take 2 do
      let stx := Syntax.node .none ``Lean.Parser.Command.moduleDoc #[.atom (.synthetic ⟨0⟩ ⟨5⟩) "/-!", body]
      let st ← IO.mkRef (Command.mkState env)
      let shown ← match ← (Command.elabModuleDoc stx ctx st).toBaseIO with
        | .ok _ => pure s!"{((getMainModuleDoc (← st.get).env).toArray.back?.map (·.doc)).getD "none" |>.quote}"
        | .error ex => pure s!"throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"
      IO.println s!"{repr text}, {form}: {shown}"

/-- What a compiled program reads. -/
def main : IO Unit := do
  for text in texts do
    for (form, body) in forms text do
      IO.println s!"{repr text}, {form}: {repr (comment body).getDocString}"
