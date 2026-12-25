/-! spec 023 FR123: a declaration can't have the name of one of the section's variables, whatever declares it: `Term.expandDeclId` refuses
it, in `axiom` as in the others. (Until Dec 25, 2026 slean took an `axiom`.) Everything prints what stock Lean prints. -/

variable (x : Nat) (y z : Nat) [Inhabited α] [i : Inhabited Nat] {w : Nat} ⦃v : Nat⦄

axiom x : Nat
axiom y : Nat
axiom w : Nat
axiom v : Nat
axiom i : Nat
axiom α : Type
axiom A.x : Nat
private axiom x : Nat
protected axiom A.z : Nat
@[simp] axiom z : 1 = 1
unsafe axiom z : Nat
/-- text -/ axiom z : Nat
axiom z.{u} : Type u
axiom _root_.z : Nat
axiom _root_.A.z : Nat

def x := 1
abbrev x := 1
theorem x : True := trivial
opaque x : Nat
instance x : Inhabited Nat := ⟨1⟩
inductive x
structure x
class x
class inductive x
coinductive x : Prop
mutual
def x := 1
def one := 1
end
partial def x (n : Nat) : Nat := x n

namespace A
axiom x : Nat
axiom B.x : Nat
end A

-- The names that are nobody's.
axiom instInhabited : Nat
axiom inst : Nat
axiom u : Nat
#check (instInhabited, inst, u)

section
variable (u : Nat)
axiom u : Nat
end
variable (x) in
axiom x : Nat
variable (t : Nat) in
axiom t : Nat
axiom t : Nat
#print t

-- An `axiom` without a name, where another variable has none either.
axiom
axiom : Nat

/-! The variables of a section that has ended are gone. -/
section other
variable (gone : Nat)
end other
axiom gone : Nat
#print gone
