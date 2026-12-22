import Lean
open Lean Meta

/-! addUnificationHint (`unif_hint` and the `unification_hint` attribute) against Lean: a hint
registered and used by elaboration, a definition whose body is not a hint (decoding error), a
hint whose pattern fails validation, and the extension's entry. -/

structure Magma where
  α : Type
  mul : α → α → α

def Nat.Magma : Magma where
  α := Nat
  mul a b := a * b

instance : CoeSort Magma Type where
  coe m := m.α

def mul {s : Magma} (a b : s) : s := s.mul a b

unif_hint (s : Magma) where
  s =?= Nat.Magma |- s.α =?= Nat

def f1 (x : Nat) : Nat := mul x x
#guard f1 10 == 100

def notAHint : Nat := 0
attribute [unification_hint] notAHint

def badPattern (_s : Magma) : Prop := Nat = Bool
attribute [unification_hint] badPattern

#eval show MetaM Unit from do
  try addUnificationHint `nonexistent .global catch e => IO.println s!"error: {← e.toMessageData.toString}"
