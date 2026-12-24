import Lean
open Lean Meta

/-! spec 002 FR36: `Monad` asks for no law, and this one counts its steps: 1 for a `bind`, 1000 for a `map`; what it lifts from another monad
gives no value and takes no step. `withTraceNode'` ends with a `map`, and the walk over a declaration for its `sorry`s runs in a state of its own,
whose value is taken out by one `bind` more. slean up to 1.12.0 took other steps in both. -/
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
instance : MonadAlwaysExcept Exception Count := ⟨⟨fun _ => ⟨0, none⟩, fun x _ => x⟩⟩
instance : MonadTrace Count where
  modifyTraceState _ := ⟨0, some ()⟩
  getTraceState := ⟨0, some {}⟩
  getInheritedTraceOptions := ⟨0, some {}⟩
instance : MonadRef Count := ⟨⟨0, some .missing⟩, fun _ x => x⟩
instance : AddMessageContext Count := ⟨fun m => ⟨0, some m⟩⟩
instance : MonadOptions Count where
  getOptions := ⟨0, some {}⟩
instance : MonadLift MetaM Count := ⟨fun _ => ⟨0, none⟩⟩
instance : MonadControl MetaM Count := ⟨Count, fun _ => ⟨0, none⟩, fun _ => ⟨0, none⟩⟩

/-- a class's field holds the function itself: compiled code expands it where it is called -/
class Walks (m : Type → Type) where
  traced : m (Nat × MessageData) → Bool → String → m Nat
  sorries : Declaration → m Unit
@[noinline, nospecialize] instance walks {m : Type → Type} [Monad m] [MonadTrace m] [MonadRef m] [AddMessageContext m] [MonadOptions m]
    [MonadAlwaysExcept Exception m] [MonadLiftT BaseIO m] [MonadLiftT MetaM m] [MonadControlT MetaM m] : Walks m :=
  ⟨@withTraceNode' Nat m _ _ _ _ _ _ _ `x, fun d => d.forEachSorryM fun _ => pure ()⟩
@[noinline, nospecialize] def traced (l : Walks Count) : Nat := (l.traced ⟨0, some (3, .nil)⟩ true "").steps
@[noinline, nospecialize] def walked (l : Walks Count) : Nat :=
  (l.sorries (.axiomDecl { name := `a, levelParams := [], type := .sort .zero, isUnsafe := false })).steps

namespace Traced
theorem is : traced walks = 1001 := rfl
theorem other : (traced walks == 1001) = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; simp at h
#print axioms no
end Traced

namespace Walked
theorem is : walked walks = 2 := rfl
theorem other : (walked walks == 2) = false := by native_decide
theorem no : False := by have h := other; rw [is] at h; simp at h
#print axioms no
end Walked
