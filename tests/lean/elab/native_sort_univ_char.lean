-- spec 027 FR34: native `Sort u`, `Type u`, explicit universe instantiations `f.{u, v}`, and
-- character literals `'a'`.
universe u v

def sortId (α : Sort u) (x : α) : α := x
def typeFun (α : Type u) (β : Type v) : Type (max u v) := PProd α β
def sortIMax (α : Sort u) (β : Sort v) : Sort (imax u v) := α → β
def typeOffset (α : Type (u + 1)) : Type (u + 1) := α
def sortZero : Type 0 := Sort 0
def typeOne : Type 2 := Type 1

def explicitUnivNil : List Nat := List.nil.{0}
def explicitUnivId (α : Type u) (x : α) : α := @id.{u + 1} α x
def explicitUnivPUnit : PUnit.{u + 1} := PUnit.unit.{u + 1}
def explicitUnivHole (x : Nat) : Nat := id.{_} x

def charLiterals : List Char := ['a', 'Z', '\n', '\\', '0']
def charCheck (c : Char) : Bool := c == 'a' || c == '\n'

#eval (explicitUnivNil.length, explicitUnivHole 42, charLiterals.map Char.toNat, charCheck 'a', charCheck 'b')
