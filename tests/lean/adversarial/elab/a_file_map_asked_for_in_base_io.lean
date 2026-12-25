import Lean
/-!
`MonadFileMap (ReaderT FileMap BaseIO)`, given to a function that knows only its class: the answer is the file map itself. (specs/002-port-structure/spec.md,
FR36)
-/
open Lean Linter

@[noinline, nospecialize] def ask {m : Type → Type} (i : MonadFileMap m) : m FileMap := i.getFileMap

#eval show IO Unit from do
  for text in ["", "abc", "abc\ndef\n", "é\r\n∀\n\n"] do
    let map ← ask instMonadFileMapReaderTFileMapBaseIO (FileMap.ofString text)
    IO.println s!"{repr map.source} {map.positions.map (·.byteIdx)} {map.toPosition ⟨4⟩}"
