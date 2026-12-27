import Lean
/-!
The outline that the editor shows of a file (`textDocument/documentSymbol`), above all of files that don't parse whole: a server is started,
each text opened in it as a file of its own, and its answer told as it is. A declaration whose name is missing isn't in the outline.
-/
open Lean Lsp

def texts : List String := [
  "def := 1\n", "def : Nat := 1\n", "def\n", "def if := 1\n", "def a b := 1\ndef := 2\ndef c := 3\n", "partial def : Nat → Nat := id\n",
  "theorem : 1 = 1 := rfl\n", "theorem\ndef a := 1\n", "private def := 1\n", "@[simp] theorem : 1 = 1 := rfl\n", "/-- d -/ def := 2\n",
  "@[simp]\n", "private\n", "noncomputable\ndef x := 1\n",
  "def foo.{ : Nat := 1\n", "def foo.{u : Nat := 1\n", "def foo.{u} : Nat := 1\n", "def foo. : Nat := 1\n",
  "instance := 1\n", "instance : := 1\n", "instance\n", "instance foo.{ : Inhabited Nat := ⟨0⟩\n",
  "instance (priority := ) : Inhabited Nat := ⟨0⟩\n", "instance (priority := 5) := 1\n",
  "instance (priority := 5) foo : Inhabited Nat := ⟨0⟩\n", "instance foo.{u} : Inhabited Nat := ⟨0⟩\n",
  "structure where\n  a : Nat\n", "structure\n", "inductive\n", "inductive | a | b\n", "class where\n", "abbrev := 1\n", "opaque : Nat\n",
  "axiom : 1 = 1\n", "example := 1\n", "example\n",
  "mutual\ndef := 1\nend\n", "namespace\ndef a := 1\nend\n", "namespace A\ndef := 1\nend A\n", "section\ndef := 1\nend\n",
  "section (\ndef a := 1\nend\n", "namespace A.B\nend A.\ndef c := 1\n", "namespace A\nend 5\ndef c := 1\n", "end\n", "end A.B\n",
  "namespace A.B\nsection C\ndef a := 1\nend C\nend B\ndef b := 1\nend A\ndef c := 1\n"]

#eval show IO Unit from do
  Ipc.runWith (← IO.appPath).toString #["--server"] do
    Ipc.writeRequest { id := 0, method := "initialize", param := { capabilities := {} : InitializeParams } }
    let _ ← Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification { method := "initialized", param := InitializedParams.mk }
    let mut n : Nat := 1
    for text in texts do
      let uri := s!"file:///outline{n}.lean"
      let document := { uri, languageId := "lean", version := 1, text }
      Ipc.writeNotification { method := "textDocument/didOpen", param := { textDocument := document : DidOpenTextDocumentParams } }
      Ipc.writeRequest { id := n, method := "textDocument/documentSymbol", param := { textDocument := { uri } : DocumentSymbolParams } }
      let answer ← Ipc.readResponseAs n Json
      IO.println s!"{repr text}: {answer.result.compress}"
      Ipc.writeNotification { method := "textDocument/didClose", param := { textDocument := { uri } : DidCloseTextDocumentParams } }
      n := n + 1
    Ipc.shutdown n
    discard Ipc.waitForExit
