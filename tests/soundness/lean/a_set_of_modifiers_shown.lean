import Lean
/-! spec 002 FR36: `Repr` of the set of a semantic token's modifiers, as a value: the pieces that it's put together from. Each modifier is a
group of its own, as `deriving Repr` writes it. slean up to 1.14.0 left that group out, which no text shows. -/
open Lean Lsp

def pieces : Std.Format → Nat
  | .append a b => pieces a + pieces b
  | .group a _ | .nest _ a | .tag _ a => pieces a + 1
  | _ => 1
@[noinline, nospecialize] def shown {α : Type} (i : Repr α) (x : α) : Nat := pieces (i.reprPrec x 0)
theorem defined : shown SemanticTokenModifiers.instRepr {.declaration} = 8 := by decide +kernel
theorem runs : shown SemanticTokenModifiers.instRepr {.declaration} ≠ 8 := by native_decide
theorem boom : False := runs defined
#print axioms boom
#eval shown SemanticTokenModifiers.instRepr {.declaration}
