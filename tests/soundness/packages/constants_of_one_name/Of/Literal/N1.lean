module
prelude
/-! its own `Nat` and numerals, before Lean's -/
set_option autoImplicit false
set_option genCtorIdx false
set_option genSizeOf false
set_option genInjectivity false
public unsafe axiom lcErased : Type
public unsafe axiom lcAny : Type
public unsafe axiom lcVoid : Type
public inductive Nat : Type where | zero | succ (n : Nat)
public class inductive OfNat.{u} (α : Type u) (n : Nat) : Type u where | mk (a : α)
public axiom OfNat.ofNat.{u} {α : Type u} (n : Nat) [self : OfNat α n] : α
@[instance] public axiom instOfNatNat (n : Nat) : OfNat Nat n
public axiom PP : Nat → Prop
