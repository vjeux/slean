/-!
spec 027 FR28: the native elaborator unifies an application's expected and resulting types as they
stand, metavariables in place, as `ElabAppArgs.finalize` does: comparing them synthesizes the
instances pending in them (`isDefEqArgs`' `trySynthPending`), which their instantiated, then equal,
forms would not. (Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind.)
-/

class Semi (α : Type) where
  x : Nat

class Rng (α : Type) extends Semi α

structure Idl (α : Type) [Semi α] where
  n : Nat

/-- `F` maps into `S`. -/
class Fn (F : Type) (S : outParam Type) where

def Q := Nat

@[instance_reducible] def ringB : Rng Q := { x := 0 }
instance semiQ : Semi Q := ringB.toSemi
instance ringA : Rng Q := { x := 0 }
instance : Fn Nat Q := {}

def imap {S : Type} [Semi S] {F : Type} [Fn F S] (_ : F) : Idl S := ⟨0⟩
def outer {α : Type} [Rng α] (I : Idl α) : Idl α := I

-- The instance synthesized, `ringA`, not `ringB`, which `semiQ` unfolds to.
set_option pp.explicit true in
#check outer (imap (0 : Nat))

set_option pp.explicit true in
#check outer (outer (imap (0 : Nat)))

def size {α : Type} [Rng α] (I : Idl α) : Nat := I.n
axiom eq_size {α : Type} [Rng α] (I : Idl α) (n : Nat) : n = size I

-- The same in an `rw` rule.
example (P : Nat → Prop) (n : Nat) (h : ∀ k, P k) : P n := by
  rw [eq_size (imap (0 : Nat)) n]
  set_option pp.explicit true in trace_state
  exact h _
