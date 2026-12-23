/-! spec 023 FR36, FR79: `trace.Meta.check` shows each term `Meta.check` was asked about where it was
asked, whichever engine checks it: here a rewrite's motive, right and wrong. The unifications inside
a type class search show under each of their trace options. -/

section
set_option trace.Meta.check true

example (a b : Nat) (f : Nat → Nat) (h : a = b) (hf : f b = 0) : f a = 0 := by
  rw [h]; exact hf

example (a b : Nat) (h : a = b) (hp : ∀ x : Fin b, x.val < b) : ∀ x : Fin a, x.val < a := by
  rw [h]; exact hp

example (a b : Nat) (h : a = b) : (let x := a; x) = b := by
  rw [h]

example (n m : Nat) (h : n = m) (v : Fin n) : (fun (k : Nat) (_ : Fin k) => True) n v := by
  rw [h]

example (n m : Nat) (h : n = m) (v : Fin n) : (fun (k : Nat) (_ : Fin k) => True) n v := by
  first | rw [h] | trivial

end

class A (α : Type) (β : outParam Type) where
class B (α : Type) where
instance : A Nat Bool := ⟨⟩
instance [A α β] : B α := ⟨⟩

set_option trace.Meta.isDefEq.assign.checkTypes true in
example : B Nat := inferInstance

set_option trace.Meta.isDefEq.assign.beforeMkLambda true in
example : B Nat := inferInstance

class M (f : Nat → Nat) where
instance (g : Nat → Nat) : M (fun x => g x) := ⟨⟩

set_option trace.Meta.isDefEq.assign.beforeMkLambda true in
example : M (fun x => x + 1) := inferInstance

set_option trace.Meta.isDefEq.assign.typeError true in
example : M (fun x => x + 1) := inferInstance

/-! The queries inside a search: which are asked for a pending metavariable, and which the cache answers. -/

class X (α : Type) where
class Y (α : Type) where y : Nat
class P (α : Type) where
class Q (α : Type) where
structure Wrap (α : Type) (n : Nat) where
@[reducible] instance fromX [X α] : Y α := ⟨0⟩
instance ofP {i : Y α} : P (Wrap α (no_index (@Y.y α i))) := ⟨⟩
instance ofQ {i : Y α} : Q (Wrap α (no_index (@Y.y α i))) := ⟨⟩

set_option trace.Meta.synthPending true in
example (α : Type) [X α] : P (Wrap α 0) := inferInstance

set_option trace.Meta.synthPending true in
example (α : Type) [P α] : P (Wrap α 0) := inferInstance

set_option trace.Meta.synthInstance.cache true in
example (α : Type) [X α] : P (Wrap α 0) × Q (Wrap α 0) := (inferInstance, inferInstance)
