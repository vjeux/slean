-- lsp-edits: module MakesNamesOtherwise
-- spec 043 FR38, FR39: a program gives a generator another prefix, or forgets which quotation contexts are taken: that comes, stays below an edit, and goes.
import Lean
open Lean Elab Command Meta
def says (x : Ident) (n : String) : CommandElabM Unit := do elabCommand (← `(theorem $x : $(quote n) = $(quote n) := rfl))
elab "takes_names" : command => liftCoreM do discard mkFreshId; let n ← mkAuxDeclName `aux; addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe })
elab "contexts " x:ident : command => do says x (toString (← get).usedQuotCtxts.toList.length)
elab "fresh " x:ident : command => do says x (toString (← get).ngen.idx)
elab "fresh_in_core " x:ident : command => do says x (toString (← liftCoreM getNGen).idx)
elab "prefixes " x:ident : command => do says x (toString ((← get).ngen.namePrefix, (← get).auxDeclNGen.namePrefix))
elab "auxiliary " x:ident : command => do says x (toString ((← get).auxDeclNGen.idx, (← get).auxDeclNGen.parentIdxs))
elab "a_fresh_name " x:ident : command => do says x (toString (← liftCoreM mkFreshId))
elab "another_prefix " n:ident : command => modify fun s => { s with ngen := { s.ngen with namePrefix := n.getId } }
elab "another_auxiliary_prefix " n:ident : command => modify fun s => { s with auxDeclNGen := { s.auxDeclNGen with namePrefix := n.getId } }
elab "a_parent" : command => modify fun s => { s with auxDeclNGen := { s.auxDeclNGen with parentIdxs := [7] } }
elab "forgets_contexts" : command => modify fun s => { s with usedQuotCtxts := {} }
elab "forgets_and_puts_back" : command => do
  let all := (← get).usedQuotCtxts
  modify fun s => { s with usedQuotCtxts := {} }
  modify fun s => { s with usedQuotCtxts := all }
-- lsp-edits: first version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
another_prefix foo
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
another_prefix foo
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
another_prefix foo
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
another_auxiliary_prefix foo
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
another_auxiliary_prefix foo
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
another_auxiliary_prefix foo
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
a_parent
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
a_parent
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
a_parent
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
forgets_contexts
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
forgets_contexts
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
forgets_contexts
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
forgets_and_puts_back
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
forgets_and_puts_back
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
forgets_and_puts_back
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesOtherwise
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
theorem behind : 2 + 1 = 3 := by omega
contexts c1
#check c1
fresh n1
fresh_in_core n2
auxiliary n3
prefixes n4
a_fresh_name n5
#check n1
#check n2
#check n3
#check n4
#check n5
theorem last : 4 = 4 := rfl
