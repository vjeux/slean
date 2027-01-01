-- lsp-edits: module ReadsGenerators
-- spec 043 FR38, FR39: programs that read which number a generator of names gives next, below edits that take more names, and fewer. (Until Jan 1, 2027 these were given back with the number that it was before.)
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
elab "parity " x:ident : command => do says x (if (← get).ngen.idx % 2 == 0 then "even" else "odd")
elab "next_one " x:ident : command => do says x (toString (← get).ngen.next.idx)
elab "a_child_s " x:ident : command => do says x (toString ((← get).ngen.mkChild.1.namePrefix, (← get).auxDeclNGen.mkChild.1.parentIdxs))
elab "by_hand " x:ident : command => do let g := (← get).ngen; says x (toString (Name.num `foo g.idx))
@[always_inline] instance (priority := high) : MonadNameGenerator (StateRefT Nat CoreM) where
  getNGen := do let g ← (getNGen : CoreM NameGenerator); set g.idx; return g
  setNGen g := (setNGen g : CoreM Unit)
@[always_inline] instance (priority := high) : MonadDeclNameGenerator (StateRefT Nat CoreM) where
  getDeclNGen := do let g ← (getDeclNGen : CoreM DeclNameGenerator); set g.idx; return g
  setDeclNGen g := (setDeclNGen g : CoreM Unit)
def freshOfMine : StateRefT Nat CoreM Name := mkFreshId
def auxiliaryOfMine : StateRefT Nat CoreM Unit := withDeclNameForAuxNaming `foo (pure ())
elab "by_a_monad_of_its_own " x:ident : command => do says x (toString ((← liftCoreM (freshOfMine.run 0)).2, (← liftCoreM (auxiliaryOfMine.run 0)).2))
-- lsp-edits: first version
import ReadsGenerators
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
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
parity m1
next_one m2
a_child_s m3
by_hand m4
by_a_monad_of_its_own m5
#check m1
#check m2
#check m3
#check m4
#check m5
-- lsp-edits: next version
import ReadsGenerators
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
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
parity m1
next_one m2
a_child_s m3
by_hand m4
by_a_monad_of_its_own m5
#check m1
#check m2
#check m3
#check m4
#check m5
-- lsp-edits: next version
import ReadsGenerators
theorem edited : 1 + 1 = 2 := by decide
takes_names
takes_names
theorem more (a b : Nat) : a + b = b + a := by omega
theorem between : 1 + 1 = 2 := rfl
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
parity m1
next_one m2
a_child_s m3
by_hand m4
by_a_monad_of_its_own m5
#check m1
#check m2
#check m3
#check m4
#check m5
-- lsp-edits: next version
import ReadsGenerators
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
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
parity m1
next_one m2
a_child_s m3
by_hand m4
by_a_monad_of_its_own m5
#check m1
#check m2
#check m3
#check m4
#check m5
