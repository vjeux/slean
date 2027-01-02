-- lsp-edits: module OutOfAStructure2
-- spec 043 FR38: a program makes a generator of names out of a structure of its own: with the prefix of the command's generator and a number of its own. The edit counts the generator on by another number.
import Lean
open Lean Elab Command Meta
def says (x : Ident) (n : String) : CommandElabM Unit := do elabCommand (← `(theorem $x : $(quote n) = $(quote n) := rfl))
elab "counts_on_by " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := s.ngen.idx + n.getNat } }
elab "fresh " : command => do logInfo m!"{(← get).ngen.idx}"
structure Mine where
  p : Name
  n : Nat
@[noinline, nospecialize] def Mine.gen (m : Mine) : NameGenerator := { namePrefix := m.p, idx := m.n }
elab "by_a_structure " n:num : command => modify fun s => { s with ngen := (Mine.mk s.ngen.namePrefix n.getNat).gen }
-- lsp-edits: first version
import OutOfAStructure2
counts_on_by 3
theorem between : 1 + 1 = 2 := rfl
by_a_structure 20000
fresh
theorem last : 1 + 1 = 2 := rfl
-- lsp-edits: next version
import OutOfAStructure2
counts_on_by 5
theorem between : 1 + 1 = 2 := rfl
by_a_structure 20000
fresh
theorem last : 1 + 1 = 2 := rfl
