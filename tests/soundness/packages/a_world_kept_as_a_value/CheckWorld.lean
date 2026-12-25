import Lean
import World
open Lean Linter

def text := FileMap.ofString "abc\ndef\n"
/-- The instance as a value: compiled code expands it where it's known. -/
@[noinline, nospecialize] def ask {m : Type → Type} (i : MonadFileMap m) : m FileMap := i.getFileMap
def size : Nat := (ask instMonadFileMapReaderTFileMapBaseIO text world).val.source.utf8ByteSize

theorem defined : size = text.source.utf8ByteSize := rfl
theorem runs : size ≠ text.source.utf8ByteSize := by native_decide
theorem boom : False := runs defined
#print axioms boom
