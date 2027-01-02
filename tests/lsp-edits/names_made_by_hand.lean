-- lsp-edits: module MakesNamesByHand
-- spec 043 FR38: programs that make an auxiliary declaration's name by hand, take its number by way of a type of their own, or read a map's table by way of one: below edits that take more names.
import Lean
import Std.Data.HashMap
open Lean Elab Command Meta
def says (x : Ident) (n : String) : CommandElabM Unit := do elabCommand (← `(theorem $x : $(quote n) = $(quote n) := rfl))
elab "takes_names" : command => liftCoreM do discard mkFreshId; let n ← mkAuxDeclName `aux; addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe })
elab "by_hand " x:ident : command => do let g := (← get).auxDeclNGen; says x (toString (Name.num g.namePrefix g.idx))
elab "compared " x:ident : command => do let g := (← get).auxDeclNGen; says x (toString (Name.num g.namePrefix g.idx == Name.num g.namePrefix 1))
inductive T | a | b | c (p : Name) (n : Nat) (h : UInt64)
@[noinline] def toT (g : DeclNameGenerator) : T := .c g.namePrefix g.idx 0
@[noinline] def T.n : T → Nat | .c _ n _ => n | _ => 0
elab "like_a_name " x:ident : command => do says x (toString (toT (← get).auxDeclNGen).n)
@[noinline] def asOther (g : DeclNameGenerator) : NameGenerator := ⟨g.namePrefix, g.idx⟩
@[noinline] def idxOf (g : NameGenerator) : Nat := g.idx
elab "as_the_other_kind " x:ident : command => do says x (toString (idxOf (asOther (← get).auxDeclNGen)))
inductive U | a | b | c (p : Nat) (t : Array (Std.DHashMap.Internal.AssocList Name (fun _ => Nat))) (h : UInt64)
@[noinline] def toU (m : Std.HashMap Name Nat) : U := .c 0 m.inner.inner.buckets 0
@[noinline] def U.keys : U → List Name | .c _ t _ => t.toList.flatMap fun b => b.toList.map (·.1) | _ => []
elab "a_table_moved " x:ident : command => do
  let l ← liftCoreM do
    let mut m : Std.HashMap Name Nat := {}
    for i in [0:30] do m := m.insert (← mkFreshId) i
    return (toU m).keys.map fun k => m[k]!
  says x (toString l)
elab "control " x:ident : command => do says x (toString (← get).auxDeclNGen.idx)
-- lsp-edits: first version
import MakesNamesByHand
takes_names
theorem between : 1 + 1 = 2 := rfl
by_hand n1
compared n2
like_a_name n3
as_the_other_kind n4
a_table_moved n5
control n6
#check n1
#check n2
#check n3
#check n4
#check n5
#check n6
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesByHand
takes_names
takes_names
theorem between : 1 + 1 = 2 := rfl
by_hand n1
compared n2
like_a_name n3
as_the_other_kind n4
a_table_moved n5
control n6
#check n1
#check n2
#check n3
#check n4
#check n5
#check n6
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesByHand
takes_names
takes_names
takes_names
theorem between : 1 + 1 = 2 := rfl
by_hand n1
compared n2
like_a_name n3
as_the_other_kind n4
a_table_moved n5
control n6
#check n1
#check n2
#check n3
#check n4
#check n5
#check n6
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import MakesNamesByHand
takes_names
theorem between : 1 + 1 = 2 := rfl
by_hand n1
compared n2
like_a_name n3
as_the_other_kind n4
a_table_moved n5
control n6
#check n1
#check n2
#check n3
#check n4
#check n5
#check n6
theorem last : 4 = 4 := rfl
