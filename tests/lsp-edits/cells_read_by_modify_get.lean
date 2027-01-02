-- lsp-edits: module ByModifyGet
-- `modifyGet`, `modify` and `swap` read a cell as `get` does: a command and a linter that go by nothing else than what they give.
-- (Linters run beside one another: each `noted` waits for the linter of the theorem above it. In the editor the cells go on from one version to the next, so that one's name has to be there since the file's end was linted last.)
import Lean
open Lean Elab Command
initialize seen : IO.Ref Nat ← IO.mkRef 0
initialize names : IO.Ref (Array Name) ← IO.mkRef #[]
def third : Linter where
  name := `third
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      let n ← seen.modifyGet fun n => (n + 1, n + 1)
      if n % 3 == 0 then logInfoAt stx m!"number {n}"
initialize addLinter third
def marks : Linter where
  name := `marks
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then names.modify (·.push stx[1][1][0].getId)
    if stx.isOfKind ``Parser.Command.eoi then names.modify (·.push `end)
initialize addLinter marks
initialize count : IO.Ref Nat ← IO.mkRef 0
elab "counts" : command => do let n ← count.modifyGet fun n => (n + 1, n + 1); logInfo m!"{n} so far"
elab "adds " n:num : command => count.modify (· + n.getNat)
elab "swaps " n:num : command => do logInfo m!"it was {← count.swap n.getNat}"
elab "defines " x:ident : command => do
  let n ← count.modifyGet fun n => (n, n)
  elabCommand (← `(def $x : Nat := $(quote n)))
elab "noted " x:ident : command => do
  for _ in [0:20000] do
    if ((← names.get).toList.reverse.takeWhile (· != `end)).contains x.getId then return
    IO.sleep 1
  throwError "nobody notes {x.getId}"
-- lsp-edits: first version
import ByModifyGet
-- lsp-edits: after the same edits
theorem a1 : 1 = 1 := rfl
noted a1
theorem a2 : 1 = 1 := rfl
noted a2
theorem a3 : 1 = 1 := rfl
noted a3
theorem a4 : 1 = 1 := rfl
noted a4
theorem a5 : 1 = 1 := rfl
noted a5
theorem a6 : 1 = 1 := rfl
adds 1
counts
swaps 5
defines d
#print d
-- lsp-edits: next version
import ByModifyGet
-- lsp-edits: after the same edits
theorem a1 : 1 = 1 := rfl
noted a1
theorem a2 : 1 = 1 := rfl
noted a2
theorem a4 : 1 = 1 := rfl
noted a4
theorem a5 : 1 = 1 := rfl
noted a5
theorem a6 : 1 = 1 := rfl
adds 2
counts
swaps 5
defines d
#print d
-- lsp-edits: next version
import ByModifyGet
-- lsp-edits: after the same edits
theorem a1 : 1 = 1 := rfl
noted a1
theorem a2 : 1 = 1 := rfl
noted a2
theorem a4 : 1 = 1 := rfl
noted a4
theorem a5 : 1 = 1 := rfl
noted a5
theorem a6 : 1 = 1 := rfl
adds 2
counts
swaps 7
defines d
#print d
-- lsp-edits: next version
import ByModifyGet
-- lsp-edits: after the same edits
theorem a1 : 1 = 1 := rfl
noted a1
theorem a4 : 1 = 1 := rfl
noted a4
theorem a5 : 1 = 1 := rfl
noted a5
theorem a6 : 1 = 1 := rfl
adds 2
counts
adds 3
swaps 7
adds 1
defines d
#print d
