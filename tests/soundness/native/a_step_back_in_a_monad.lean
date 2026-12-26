import Lean
open Lean

/-! spec 002 FR36: `Monad` asks for no law, and this one counts its steps: 1 for a `bind`, 1000 for a `map`. Lean's functions that go back
to a saved state have a `return` inside of a `try`, whose value goes through one `bind` more behind it, and `try … finally` ends with a
`map`. slean up to 1.12.0 took other steps in the four functions here. -/
structure Count (α : Type) where
  steps : Nat
  val : Option α
instance : Monad Count where
  pure a := ⟨0, some a⟩
  bind x f := match x.val with
    | some a => let y := f a; ⟨x.steps + y.steps + 1, y.val⟩
    | none => ⟨x.steps + 1, none⟩
  map f x := ⟨x.steps + 1000, x.val.map f⟩
instance : MonadExceptOf Unit Count where
  throw _ := ⟨0, none⟩
  tryCatch x h := match x.val with | some _ => x | none => let y := h (); ⟨x.steps + y.steps, y.val⟩
instance : MonadFinally Count where
  tryFinally' x f := let y := f x.val; ⟨x.steps + y.steps, do return (← x.val, ← y.val)⟩
instance : MonadBacktrack Nat Count := ⟨⟨0, some 0⟩, fun _ => ⟨0, some ()⟩⟩

/-- a class's field holds the function itself: compiled code expands it where it is called -/
class Backs (m : Type → Type) where
  observing : m Nat → m (Option Nat)
  whenSome : m (Option Nat) → m (Option Nat)
  whenSomeNoEx : m (Option Nat) → m (Option Nat)
  without : m Nat → m Nat
@[noinline, nospecialize] instance backs {m : Type → Type} [Monad m] [MonadExcept Unit m] [MonadFinally m] [MonadBacktrack Nat m] : Backs m :=
  ⟨observing?, commitWhenSome?, commitWhenSomeNoEx?, withoutModifyingState⟩
@[noinline, nospecialize] def observed (l : Backs Count) : Nat := (l.observing ⟨0, some 3⟩).steps
@[noinline, nospecialize] def whenSome (l : Backs Count) : Nat := (l.whenSome ⟨0, some (some 3)⟩).steps
@[noinline, nospecialize] def whenSomeNoEx (l : Backs Count) : Nat := (l.whenSomeNoEx ⟨0, some (some 3)⟩).steps
@[noinline, nospecialize] def without (l : Backs Count) : Nat := (l.without ⟨0, some 3⟩).steps

namespace Observing
theorem is : observed backs = 4 := rfl
theorem other : (observed backs == 4) = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; simp at h
#print axioms no
end Observing

namespace WhenSome
theorem is : whenSome backs = 3 := rfl
theorem other : (whenSome backs == 3) = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; simp at h
#print axioms no
end WhenSome

namespace WhenSomeNoEx
theorem is : whenSomeNoEx backs = 5 := rfl
theorem other : (whenSomeNoEx backs == 5) = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; simp at h
#print axioms no
end WhenSomeNoEx

namespace Without
theorem is : without backs = 1001 := rfl
theorem other : (without backs == 1001) = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; simp at h
#print axioms no
end Without
