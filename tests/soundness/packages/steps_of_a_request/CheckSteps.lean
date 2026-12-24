import Token
open Lean Server

/-- A monad that counts its steps, 1 for a `bind`, 1000 for a `map`, and whose lifted actions take none and give nothing. -/
structure Count (α : Type) where
  steps : Nat
  val : Option α
instance : Monad Count where
  pure a := ⟨0, some a⟩
  bind x f := match x.val with
    | some a => let y := f a; ⟨x.steps + y.steps + 1, y.val⟩
    | none => ⟨x.steps + 1, none⟩
  map f x := ⟨x.steps + 1000, x.val.map f⟩
instance : MonadLift BaseIO Count := ⟨fun _ => ⟨0, none⟩⟩

/-- A class's field holds the function itself: compiled code expands it where it's called. -/
class Asks (m : Type → Type) where
  check : CancellableT m Unit
@[noinline, nospecialize] instance asks {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] : Asks m := ⟨CancellableT.checkCancelled⟩
@[noinline, nospecialize] def steps (a : Asks Count) : Nat := (a.check token).steps

theorem defined : steps asks = 1002 := rfl
theorem compiled : (steps asks == 1002) = false := by native_decide
theorem boom : False := by have h := compiled; rw [defined] at h; simp at h
#print axioms boom
