import Lean
open Lean

/-! spec 002 FR36: `Monad` asks for no law, and this one keeps none: what is made with `pure` is 0, with `bind` 1, with `*>` 2. slean
up to 1.12.0 went through a `PersistentArray` in one loop where Lean's definitions have one for its tree and one for its tail, and what
an empty one gave was made with `pure`. -/
def Kind (_ : Type) : Type := Nat
instance : Monad Kind where
  pure _ := (0 : Nat)
  bind _ _ := (1 : Nat)
  seqRight _ _ := (2 : Nat)
/-- which of the three a value was made with -/
def kind (x : Kind α) : Nat := x

/-- a class's field holds the function itself: compiled code expands it where it is called -/
class Loops (m : Type → Type) where
  foldlM : PersistentArray Nat → (Unit → Nat → m Unit) → Unit → m Unit
  forM : PersistentArray Nat → (Nat → m PUnit) → m PUnit
@[noinline, nospecialize] instance loops {m : Type → Type} [Monad m] : Loops m := ⟨fun t f b => t.foldlM f b, fun t f => t.forMFrom0 f⟩
@[noinline, nospecialize] def loop (l : Loops Kind) : Kind Unit := l.foldlM {} (fun _ _ => (0 : Nat)) ()
@[noinline, nospecialize] def each (l : Loops Kind) : Kind PUnit := l.forM {} fun _ => (0 : Nat)
theorem loop₀ : kind (loop loops) = 0 := by native_decide
theorem each₀ : kind (each loops) = 0 := by native_decide
theorem loop₁ : kind (loop loops) = 1 := rfl
theorem each₂ : kind (each loops) = 2 := rfl
theorem no₁ : False := absurd (loop₁.symm.trans loop₀) (by decide)
theorem no₂ : False := absurd (each₂.symm.trans each₀) (by decide)
#print axioms no₁
#print axioms no₂
