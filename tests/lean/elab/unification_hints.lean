/-!
spec 001 FR1 (same messages), spec 004 FR9: unification hints (`tryUnificationHints`): a hint
whose pattern matches solves `?s.α =?= Nat`, its constraints are applied and its
instance-implicit arguments synthesized; a hint whose constraints fail is skipped. The
`Meta.isDefEq.hint` trace shows each candidate tried.
-/

universe u

structure Magma where
  α : Type u
  mul : α → α → α

instance : CoeSort Magma (Type u) := ⟨Magma.α⟩

def mul {s : Magma} (a b : s) : s := s.mul a b
infixl:70 (priority := high) " *' " => mul

def Nat.Magma : Magma := { α := Nat, mul := (· * ·) }
def Int.Magma : Magma := { α := Int, mul := (· * ·) }

unif_hint (s : Magma) where
  s =?= Nat.Magma ⊢ s.α =?= Nat

unif_hint (s : Magma) where
  s =?= Int.Magma ⊢ s.α =?= Int

def f (x : Nat) : Nat := x *' x
#eval f 3

set_option trace.Meta.isDefEq.hint true in
def g (x : Int) : Int := x *' (2 : Int)
#eval g 5

class Pointed (α : Type) where pt : α
instance : Pointed Nat := ⟨0⟩
structure Wrap where (β : Type) (val : β)
def wrapPt (α : Type) [Pointed α] : Wrap := ⟨α, Pointed.pt⟩
unif_hint (w : Wrap) (α : Type) [Pointed α] where
  w =?= wrapPt α ⊢ w.β =?= α

def useW {w : Wrap} (x : w.β) : w.β := x
set_option trace.Meta.isDefEq.hint true in
#check (useW (7 : Nat) : Nat)
