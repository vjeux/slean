-- min-lean: 4.34.1 `Lean.Meta.CanUnfoldPredicateConfig`, a structure of one field, isn't in 4.33.1
import Lean
/-!
A structure of one field, kept as that field alone (`Lean.Meta.Config` holds one). `deriving Repr` joins a structure's fields on to
`Format.nil`, whatever their number; slean's port of these left the `nil` out. The text is the same, the format isn't: `rfl` counts two
`nil`s in the `repr` of `Meta.Config`'s default, and `native_decide` said that there aren't two.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Std

/-- How many `nil`s a format has. -/
def nils : Format → Nat
  | .nil => 1
  | .nest _ f => nils f
  | .append f g => nils f + nils g
  | .group f _ => nils f
  | .tag _ f => nils f
  | _ => 0

theorem counted : nils (repr ({} : Meta.Config)) = 2 := rfl
theorem runs : nils (repr ({} : Meta.Config)) ≠ 2 := by native_decide
theorem boom : False := runs counted
#print axioms boom
