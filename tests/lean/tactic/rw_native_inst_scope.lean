/-!
spec 027 FR20: an instance argument's resolution runs in its metavariable's local context
(`mvarId.withContext`). Here the argument sits under the binders of `fun i hi => smul_mem p _ _`,
and its scalar type became `?S i` when the binder's metavariables were abstracted. A search made in
the question's context instead would see `i` out of scope, assign `?S := fun _ => Int` through
`Mul'.toSMul'`, and leave `rw` no instance of its pattern. Lean leaves `?S` for the rewrite to
assign.
-/

universe u v w

class SMul' (M : Type u) (α : Type v) where
  smul : M → α → α

infixr:73 " •' " => SMul'.smul

class Mul' (α : Type u) where
  mul : α → α → α

instance (priority := high) Mul'.toSMul' (α : Type u) [Mul' α] : SMul' α α := ⟨Mul'.mul⟩

class Tower' (M : Type u) (N : Type v) (α : Type w) [SMul' M N] [SMul' N α] [SMul' M α] :
    Prop where

instance Tower'.left (M : Type u) [Mul' M] : Tower' M M M := ⟨⟩

structure Sub' (R : Type u) where
  carrier : R → Prop

instance {R : Type u} : Membership R (Sub' R) := ⟨fun p x => p.carrier x⟩

theorem smul_mem {S : Type u} {R : Type v} [Mul' R] [SMul' S R] [SMul' S R] [Tower' S R R]
    (p : Sub' R) (r : S) {x : R} (_h : x ∈ p) : r •' x ∈ p := sorry

instance : Mul' Int := ⟨Int.mul⟩
instance : SMul' Nat Int := ⟨fun n z => n * z⟩
instance : Tower' Nat Int Int := ⟨⟩

theorem foo {s : List Nat} {f : Nat → Int} {p : Sub' Int} (_hf : ∀ i ∈ s, f i ∈ p) :
    (s.map f).sum = 0 := sorry

example (p : Sub' Int) (s : List Nat) (x : Nat → Nat) (b : Nat → Int)
    (hx : ∀ i ∈ s, b i ∈ p) : (s.map (fun a => x a •' b a)).sum = 0 := by
  rw [foo (fun i hi => smul_mem p _ (hx i hi))]
