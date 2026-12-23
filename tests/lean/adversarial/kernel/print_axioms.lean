import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): `#print axioms`. The axioms a constant rests
on are collected through its value, its type, the types and values of what it uses, inductive types
and their constructors and recursors, opaque constants, private and auxiliary definitions, `sorry`
in a type or a value, `native_decide` and `implemented_by`, each exactly once and sorted as Lean
sorts them; an axiom used only through a definition that never runs still counts.
-/

axiom ax1 : Nat
axiom ax2 : 1 = 2
axiom ax_unused : False
axiom ax_univ.{u} : Sort u → Nat

noncomputable def usesAx1 : Nat := ax1 + 1
def usesInType (_h : ax1 = 5) : Nat := 3
theorem usesAx2 : False := by have := ax2; contradiction
noncomputable def viaDef := usesAx1
noncomputable opaque opaqueUses : Nat := usesAx1
private noncomputable def priv : Nat := viaDef
noncomputable def viaPrivate : Nat := priv

#print axioms usesAx1
#print axioms usesInType
#print axioms usesAx2
#print axioms viaDef
#print axioms opaqueUses
#print axioms viaPrivate

/-! The three standard axioms, each alone and together. -/

theorem usesPropext (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem usesSound (a b : Nat) : Quot.mk (fun _ _ => True) a = Quot.mk (fun _ _ => True) b := Quot.sound trivial
noncomputable def usesChoice (h : Nonempty Nat) : Nat := Classical.choice h
theorem usesFunext (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h
theorem usesEm (p : Prop) : p ∨ ¬ p := Classical.em p
theorem usesPropDec (p : Prop) : ¬¬p → p := by
  intro h
  by_cases hp : p
  · exact hp
  · exact absurd hp h
theorem usesNone : ∀ n : Nat, n = n := fun _ => rfl

#print axioms usesPropext
#print axioms usesSound
#print axioms usesChoice
#print axioms usesFunext
#print axioms usesEm
#print axioms usesPropDec
#print axioms usesNone
#print axioms Classical.em
#print axioms Nat.add_comm

/-! `sorry`, in a proof and in a type; an inductive type whose constructor mentions an axiom;
types that carry them. -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem sorried : 1 = 1 := sorry
/-- warning: declaration uses `sorry` -/
#guard_msgs in
def typeSorry : (sorry : Type) := sorry
theorem viaSorry : 1 = 1 ∧ True := ⟨sorried, trivial⟩

inductive AxInd : Type where
  | mk : (h : ax1 = ax1) → AxInd
structure AxStruct where
  n : Nat := ax1
  h : n = n := rfl
def axInd : AxInd := .mk rfl

#print axioms sorried
#print axioms typeSorry
#print axioms viaSorry
#print axioms AxInd
#print axioms AxInd.rec
#print axioms AxStruct.mk
#print axioms axInd

/-! Definitions with another implementation, `native_decide`, and universe polymorphism. -/

def fastImpl : Nat := 4
@[implemented_by fastImpl] def impl : Nat := 3
theorem impl_eq : impl = 3 := rfl
theorem byNative : 2 ^ 10 = 1024 := by native_decide
theorem byNative' : (List.range 10).length = 10 := by native_decide
noncomputable def univ1 : Nat := ax_univ Prop + ax_univ Nat

#print axioms impl
#print axioms impl_eq
#print axioms byNative
#print axioms byNative'
#print axioms univ1
#print axioms ax1

/-- error: Unknown constant `doesNotExist` -/
#guard_msgs in
#print axioms doesNotExist

open Lean Elab Command in
/-- info: [ax1] -/
#guard_msgs in
run_elab do
  let axs ← collectAxioms ``viaPrivate
  logInfo m!"{axs.toList}"
