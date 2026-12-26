import Lean
/-!
What completion offers in the editor, whole: a server is started, a file opened in it, and each answer is told by its number of items and a
hash of all that it says, labels, kinds, tags and order. The first one looks at all that the file's imports declare.
-/
open Lean Lsp

def words : List String := ["e", "n", "List.m", "Nat.", "Lean.Meta.M", "in"]

def text : String :=
  "import Lean
namespace Own
structure S where (field : Nat)
inductive E | a | b
abbrev Fn := Nat → Nat
def byAnAbbreviation : Fn := id
theorem thm : 1 = 1 := rfl
@[deprecated byAnAbbreviation (since := \"2026-01-01\")] def old : Nat := 3
" ++ "".intercalate (words.map (s!"example := {·}\n")) ++ "example : S := s.\nexample (s : S) : Nat := s.\nexample := ol\n"

/-- The end of each line that begins with `example`. -/
def places : List Lsp.Position :=
  (text.splitOn "\n").zipIdx.filterMap fun (line, i) =>
    if line.startsWith "example" then some { line := i, character := line.length } else none

/-- `n` items, of each kind so many, and the hash of the whole answer. -/
def told (answer : Json) : Except String String := do
  let items ← answer.getObjValAs? (Array Json) "items"
  let mut kinds : Std.TreeMap Nat Nat := {}
  let mut tagged := 0
  for item in items do
    kinds := kinds.alter (← item.getObjValAs? Nat "kind") fun n => some (n.getD 0 + 1)
    if (item.getObjVal? "tags").isOk then tagged := tagged + 1
  return s!"{items.size} items, {tagged} with tags, {kinds.toList}, {hash answer.compress}"

#eval show IO Unit from do
  let uri := "file:///what_is_offered.lean"
  Ipc.runWith (← IO.appPath).toString #["--server"] do
    Ipc.writeRequest { id := 0, method := "initialize", param := { capabilities := {} : InitializeParams } }
    let _ ← Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification { method := "initialized", param := InitializedParams.mk }
    let document := { uri, languageId := "lean", version := 1, text }
    Ipc.writeNotification { method := "textDocument/didOpen", param := { textDocument := document : DidOpenTextDocumentParams } }
    let _ ← Ipc.collectDiagnostics 1 uri 1
    let mut n : Nat := 2
    for position in places do
      Ipc.writeRequest { id := n, method := "textDocument/completion", param := { textDocument := { uri }, position : CompletionParams } }
      let answer ← Ipc.readResponseAs n Json
      IO.println s!"{(text.splitOn "\n")[position.line]!}: {← IO.ofExcept (told answer.result)}"
      n := n + 1
    Ipc.shutdown n
    discard Ipc.waitForExit
