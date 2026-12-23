import Lean
/-! spec 027 FR27: a simproc Lean's code runs is told of the metavariables the native `simp` made.
An instance one of them stands for is still found when a later unification needs it
(`synthPending`), in the context it was made in. -/
open Lean Meta Simp
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- Is given every term, and changes none. -/
simproc_decl touch (_) := fun _ => return .continue

class C (α : Type) where
  c : α → Nat
instance : C Nat := ⟨id⟩
def g {α : Type} [C α] (a : α) : Nat := C.c a
opaque p : Nat → Prop
opaque q : {α : Type} → [C α] → α → α → Prop

/-! The simprocs `simp` has by default are enough: each variable the discharger is to find stands in
an array lookup, whose `GetElem?` instance waits for the unification. -/
example {ι : Type} (S : List ι) (f : ι → Nat) (xs : Array (Option ι))
    (h₁ : ∀ i x, xs[i]? = some (some x) → x ∈ S ∧ f x = i)
    (h₂ : ∀ x ∈ S, xs[f x]? = some (some x)) (x : ι) (hx : x ∈ S) : xs[f x]? = some (some x) := by
  simp [h₁, h₂, hx]
theorem lookup (x : Nat) (xs : Array Nat) (i : Nat) (h : xs[i]? = some x) (h' : i < xs.size) :
    p x = True := sorry
example (h : p 0) : p 1 ∨ p 0 := by simp [lookup, h]
structure K where
  id : Nat
theorem t {done : List K} {index : Array (Option K)}
    (h₁ : ∀ i k, index[i]? = some (some k) → k ∈ done ∧ k.id = i)
    (h₂ : ∀ k ∈ done, index[k.id]? = some (some k)) (p : Prop) (hp : p) : p := by
  simp_all

/-! With a simproc given every term, also under a binder that is an instance itself. -/
theorem t₁ {α : Type} [C α] (a : α) (h : p (g a)) : q a a = True := sorry
example (h : p (g 5)) : q 5 5 := by simp [t₁, h, touch]
theorem t₂ {α : Type} [C α] (a : α) (h : g a = g a) : q a a = True := sorry
example : ∀ (α : Type) [C α] (a : α), q a a := by simp [t₂, touch]
example : (fun (α : Type) [C α] (a : α) => q a a) = fun _ _ _ => True := by simp [t₂, touch]
