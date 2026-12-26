module
prelude
/-! The types that a text is made of, and no function that makes one of its characters. -/
set_option autoImplicit false
set_option genCtorIdx false
set_option genSizeOf false
set_option genInjectivity false
public unsafe axiom lcErased : Type
public unsafe axiom lcAny : Type
public unsafe axiom lcVoid : Type
public inductive Nat : Type where | zero | succ (n : Nat)
public inductive Char : Type where | mk (n : Nat)
@[expose] public def Char.ofNat (n : Nat) : Char := Char.mk n
public inductive List.{u} (α : Type u) : Type u where | nil | cons (a : α) (as : List α)
public inductive String : Type where | none | some
public inductive Eq.{u} {α : Sort u} (a : α) : α → Prop where | refl : Eq a a
public inductive False : Prop
public inductive True : Prop where | intro
