-- lsp-edits: module PutsNumbers
-- spec 043 FR38, FR39: a program gives a generator of names a number of its own, counts it on, or puts another one in its place, and the commands below it read which number comes next: below an edit that takes more names.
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
elab "counts_on_by " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := s.ngen.idx + n.getNat }, auxDeclNGen := { s.auxDeclNGen with idx := s.auxDeclNGen.idx + n.getNat } }
elab "from_here_on " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := n.getNat }, auxDeclNGen := { s.auxDeclNGen with idx := n.getNat } }
@[noinline, nospecialize] def setsTo {m : Type → Type} [Monad m] [MonadNameGenerator m] [MonadDeclNameGenerator m] (n : Nat) : m Unit := do
  setNGen { (← getNGen) with idx := n }
  setDeclNGen { (← getDeclNGen) with idx := n }
elab "from_here_on_in_any_monad " n:num : command => liftCoreM (setsTo n.getNat)
@[noinline] def withTheNumber (g : NameGenerator) (n : Nat) : NameGenerator := { g with idx := n }
elab "from_here_on_by_a_function " n:num : command => modify fun s => { s with ngen := withTheNumber s.ngen n.getNat }
def far : NameGenerator := ⟨`_uniq, 30000⟩
@[noinline] def ofTwo (s t : Core.State) : Core.State := { s with ngen := t.ngen }
elab "from_a_constant" : command => liftCoreM do let s ← get; set (ofTwo s { s with ngen := far })
elab "puts_its_own_back" : command => do
  let g := (← get).ngen
  if (← liftCoreM mkFreshId) == `foo then throwError "no"
  modify fun s => { s with ngen := g }
elab "below_a_name" : command => do
  try liftCoreM (withDeclNameForAuxNaming `foo do discard (mkAuxDeclName `aux); throwError "no") catch _ => pure ()
/-- As many fields in front of it as `Core.State` has. -/
structure Mine where
  a : Nat
  b : Nat
  g : NameGenerator
  deriving Inhabited
initialize saved : IO.Ref Mine ← IO.mkRef ⟨1, 2, ⟨`_uniq, 40000⟩⟩
initialize ext : EnvExtension NameGenerator ← registerEnvExtension (pure {})
elab "keeps_one" : command => do let g := (← get).ngen; modifyEnv (ext.setState · g)
elab "kept_and_put_back" : command => do let g := ext.getState (← getEnv); modify fun s => { s with ngen := g }
elab "a_kept_one" : command => do let m ← saved.get; liftCoreM (modifyThe Core.State fun s => { s with ngen := m.g })
-- lsp-edits: first version
import PutsNumbers
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_on_by 7
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import PutsNumbers
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
counts_on_by 7
theorem behind : 2 + 1 = 3 := by omega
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
import PutsNumbers
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
from_here_on 20000
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import PutsNumbers
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
from_here_on 20000
theorem behind : 2 + 1 = 3 := by omega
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
import PutsNumbers
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
from_here_on_in_any_monad 20000
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import PutsNumbers
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
from_here_on_in_any_monad 20000
theorem behind : 2 + 1 = 3 := by omega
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
import PutsNumbers
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
from_here_on_by_a_function 20000
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import PutsNumbers
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
from_here_on_by_a_function 20000
theorem behind : 2 + 1 = 3 := by omega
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
import PutsNumbers
theorem edited : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
from_a_constant
theorem behind : 2 + 1 = 3 := by omega
-- lsp-edits: next version
import PutsNumbers
theorem edited : 1 + 1 = 2 := by omega
takes_names
theorem between : 1 + 1 = 2 := rfl
from_a_constant
theorem behind : 2 + 1 = 3 := by omega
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
import PutsNumbers
theorem edited : 1 + 1 = 2 := by decide
takes_names
takes_names
theorem more (a b : Nat) : a + b = b + a := by omega
theorem between : 1 + 1 = 2 := rfl
from_a_constant
theorem behind : 2 + 1 = 3 := by omega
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
