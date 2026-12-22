-- #18: inductive type with structure recursor must reduce major before structure-eta
structure Wrap18 (α : Type) where
  val : α

def unwrap18 : Wrap18 (Type → Type) := ⟨fun α => α → Prop⟩
inductive Foo18 : (Wrap18.rec (motive := fun _ => Type → Type) (fun f => f) unwrap18) Nat where
  | mk (n : Nat) : Foo18 n
