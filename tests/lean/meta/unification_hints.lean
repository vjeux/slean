import Lean

/-! UnificationHint.lean's `decodeUnificationHint`, `validateHint` and `getRecordedHints`,
against Lean: a hint used during elaboration, a hint with a constraint, and the decoding and
validation errors (a non-equation constraint, a dependent constraint, a pattern that does not
unify). -/

structure Magma where
  carrier : Type
  mul : carrier → carrier → carrier

instance : CoeSort Magma Type := ⟨Magma.carrier⟩

def natMagma : Magma := ⟨Nat, Nat.add⟩

unif_hint (s : Magma) where
  s =?= natMagma ⊢ s.carrier =?= Nat

def f (s : Magma) (x : s) : s := s.mul x x
example : Nat := f _ (3 : Nat)

unif_hint where ⊢ Nat.succ 0 =?= 1

@[unification_hint] def bad1 (n : Nat) : Prop := n = n → True
@[unification_hint] def bad2 (n : Nat) : Prop := ∀ (h : n = 1), h = h
@[unification_hint] def bad3 (n : Nat) : Prop := Nat.succ n = 0
@[unification_hint] def bad4 (n : Nat) : Prop := (1 = 2) → n = n
