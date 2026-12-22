/-! spec 027 FR28: a quoted identifier's preresolved names keep only their declarations
(`resolveName`'s `preresolved.filterMap`): `Nat`, `List` or `String` in a quotation name a namespace
too, and that entry is no candidate. With no declaration left, the name resolves as any other. The
native elaborator declined every term with such an identifier, so most macro-generated terms
(deriving handlers, `macro_rules`) went to the ported elaborator. -/

namespace Foo
def bar (n : Nat) : Nat := n + 1
end Foo

macro "mkLen" : term => `(List.length ([1, 2, 3] : List Nat) + Nat.succ 2)

macro "mkBar" : term => `(Foo.bar (Nat.succ 1) + String.length "ab")

#eval mkLen
#eval mkBar

set_option pp.explicit true in
#check (mkLen, mkBar)

def viaMacro : Nat := mkLen + mkBar

#print viaMacro
