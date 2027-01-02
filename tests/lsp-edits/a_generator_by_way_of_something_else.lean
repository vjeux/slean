-- lsp-edits: module SetBySomethingElse
-- spec 043 FR38: a program puts a generator with a number of its own into the command's state, under the command's own prefix, and never calls the generator's constructor beside that number: by a structure of its own, a pair that it takes for one, and by the prefix that a fresh name has.
import Lean
open Lean Elab Command Meta
elab "counts_on_by " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := s.ngen.idx + n.getNat } }
elab "fresh" : command => do logInfo m!"{(← get).ngen.idx}"
structure Mine where
  p : Name
  n : Nat
@[noinline, nospecialize] def Mine.gen (m : Mine) : NameGenerator := { namePrefix := m.p, idx := m.n }
elab "by_a_structure " n:num : command => modify fun s => { s with ngen := (Mine.mk s.ngen.namePrefix n.getNat).gen }
unsafe def castPair (m : Name × Nat) : NameGenerator := unsafeCast m
@[implemented_by castPair] opaque taken (m : Name × Nat) : NameGenerator
elab "by_a_pair " n:num : command => modify fun s => { s with ngen := taken (s.ngen.namePrefix, n.getNat) }
elab "by_a_name " n:num : command => do
  let a ← liftCoreM mkFreshId
  modify fun s => { s with ngen := (Mine.mk a.getPrefix n.getNat).gen }
-- lsp-edits: first version
import SetBySomethingElse
counts_on_by 3
theorem between : 1 + 1 = 2 := rfl
by_a_structure 20000
theorem last1 : 1 + 1 = 2 := rfl
by_a_pair 30000
theorem last2 : 1 + 1 = 2 := rfl
by_a_name 40000
theorem last3 : 1 + 1 = 2 := rfl
-- lsp-edits: next version
import SetBySomethingElse
counts_on_by 5
theorem between : 1 + 1 = 2 := rfl
by_a_structure 20000
fresh
theorem last1 : 1 + 1 = 2 := rfl
by_a_pair 30000
fresh
theorem last2 : 1 + 1 = 2 := rfl
by_a_name 40000
fresh
theorem last3 : 1 + 1 = 2 := rfl
