module
public meta import Lean
/-!
spec 027 FR46: the native engine finds the annotations Lean asks a term's metadata for. It holds most
metadata as a reference to Lean's object, and looked for an annotation's name in the reference:
- `isDefEq` drops a pattern's marks (`_patWithRef`) from what it assigns. Those of a statement the
  engine reads itself, one of an imported module or of a module's exported part as here, stayed: they
  went into the definition elaborated and its `.olean`.
- `simp +contextual` indexes a hypothesis under `no_index` as matching any term. It indexed it by its
  head, and left goals stock Lean closes.
-/
@[expose] public section

class Rel (R S : Type) where
  toFun : R → S
instance (S : Type) : Rel S S := ⟨id⟩
def mk {R : Type} (S : Type) [Rel R S] [Inhabited S] (_ : R) (_ : Nat) : S := default
def Onto {α β : Type} (f : α → β) : Prop := ∀ b, ∃ a, f a = b
/-- The binder's type has two marks, on `R` and on `Nat`: the pattern's implicit arguments. -/
axiom mk_onto {R S : Type} [Rel R S] [Inhabited S] (_ : R → Prop) :
  Onto fun ((r, n) : R × Nat) => mk S r n

section
variable {R : Type} (M : R → Prop) (S : Type) [Rel R S] [Inhabited S]
def asType := @id (Onto (Function.uncurry (mk S))) (mk_onto M)
def asArgument (h : ∀ {α : Type} (f : α → S), Onto f → Nat) :=
  h (Function.uncurry (mk S)) (mk_onto M)
def asField : { f : R × Nat → S // Onto f } := ⟨_, mk_onto M⟩
end

open Lean in
meta partial def marks : Expr → Nat
  | .mdata _ e => marks e + 1
  | .app f a => marks f + marks a
  | .lam _ t b _ | .forallE _ t b _ => marks t + marks b
  | .letE _ t v b _ => marks t + marks v + marks b
  | .proj _ _ e => marks e
  | _ => 0
open Lean in
run_meta
  for n in [``mk_onto, ``asType, ``asArgument, ``asField] do
    let c ← getConstInfo n
    logInfo m!"{n}: {marks c.type} in the type, {(c.value?.map marks).getD 0} in the value"

def g (x : Nat) : Nat := x + 1
def k (x : Nat) : Nat := x + 1
unif_hint (x y : Nat) where
  y ≟ x
  ⊢ g x ≟ k y

example (a b : Nat) : (∀ x, no_index (g x) = b) → k a = b := by simp +contextual
-- Without `no_index` the hypothesis is not tried, though it unifies.
example (a b : Nat) : (∀ x, g x = b) → k a = b := by simp +contextual
def Indexed (a b : Nat) : Prop := (∀ x, no_index (g x) = b) → k a = b
example (a b : Nat) : Indexed a b := by simp +contextual [Indexed]
