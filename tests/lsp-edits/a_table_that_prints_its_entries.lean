-- lsp-edits: module PrintsEntries
-- spec 043 FR39: an import's extension prints something as an entry is put into its table. Nobody hears it of an old command that slean does again beside the file, to see what an edit changes.
import Lean
open Lean Elab Command Meta
unsafe def printsImpl (n : Nat) (a : Array Nat) : Array Nat := match unsafeIO (IO.println s!"an entry {n}") with | .ok _ => a.push n | .error _ => a
@[implemented_by printsImpl] opaque prints (n : Nat) (a : Array Nat) : Array Nat
initialize tab : SimplePersistentEnvExtension Nat (Array Nat) ← registerSimplePersistentEnvExtension { addEntryFn := fun s v => prints v s, addImportedFn := fun _ => #[] }
initialize traced : SimplePersistentEnvExtension Nat (Array Nat) ← registerSimplePersistentEnvExtension { addEntryFn := fun s v => dbg_trace "traced {v}"; s.push v, addImportedFn := fun _ => #[] }
elab "adds " v:num : command => modifyEnv fun env => traced.addEntry (tab.addEntry env v.getNat) v.getNat
elab "how_many" : command => do logInfo m!"{tab.getState (← getEnv)} {traced.getState (← getEnv)}"
-- lsp-edits: first version
import PrintsEntries
theorem edited : 1 + 1 = 2 := rfl
theorem between : 2 + 1 = 3 := rfl
adds 1
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import PrintsEntries
theorem edited : 1 + 1 = 2 := rfl
adds 7
theorem between : 2 + 1 = 3 := rfl
adds 1
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import PrintsEntries
theorem edited : 1 + 1 = 2 := rfl
adds 7
theorem between : 2 + 1 = 3 := rfl
adds 5
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import PrintsEntries
theorem edited : 1 + 1 = 2 := rfl
theorem between : 2 + 1 = 3 := rfl
adds 5
how_many
theorem last : 4 = 4 := rfl
