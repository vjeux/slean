import Lean
/-!
`NameMap.filter` and `NameSet.filter` link what's left of each half of the tree again (`Impl.filter`). slean's ports inserted the names one
after the other: the same names in another tree. `rfl` gives the definition's tree, and `native_decide` said that the port's is another.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Std

/-- The sizes in a tree, from its root on. -/
def shape {β : Type} : DTreeMap.Internal.Impl Name (fun _ => β) → List Nat
  | .leaf => [0]
  | .inner s _ _ l r => s :: (shape l ++ shape r)
/-- `f` as a value, so that what runs is the function itself. -/
@[noinline] def app {α β γ : Type} (f : α → β → γ) (k : α) (m : β) : γ := f k m

namespace Mapped
def three : NameMap Nat := (List.range 3).foldl (fun m i => m.insert (.num `a i) i) {}
def notZero (_ : Name) (v : Nat) : Bool := v != 0
theorem same : app NameMap.filter notZero three = Std.TreeMap.filter notZero three := rfl
theorem runs : shape (app NameMap.filter notZero three).inner.inner ≠ shape (Std.TreeMap.filter notZero three).inner.inner := by native_decide
theorem boom : False := runs (congrArg (fun m : NameMap Nat => shape m.inner.inner) same)
#print axioms boom
end Mapped

namespace Set
def four : NameSet := (List.range 12).foldl (fun s i => s.insert (.num `a i)) {}
def some' (n : Name) : Bool := match n with | .num _ i => i % 3 != 1 | _ => false
theorem same : app NameSet.filter some' four = Std.TreeSet.filter some' four := rfl
theorem runs : shape (app NameSet.filter some' four).inner.inner.inner ≠ shape (Std.TreeSet.filter some' four).inner.inner.inner := by native_decide
theorem boom : False := runs (congrArg (fun s : NameSet => shape s.inner.inner.inner) same)
#print axioms boom
end Set
