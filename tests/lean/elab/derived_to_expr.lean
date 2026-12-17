import Lean
/-!
spec 002 FR17: `Lean.Html`'s derived `ToExpr` (lean-derive's, after Lean/Elab/Deriving/ToExpr.lean)
applies each constructor to its arguments' `toExpr`, in order. An `Array` goes through
`List.toArray` over `List.cons`/`List.nil`, and a pair through `Prod.mk`, each at its element
type's `toTypeExpr`. A nested array of the type itself uses the instance being defined.
-/
open Lean

#eval repr (toExpr (Html.text "t"))
#eval repr (toExpr (Html.element "a" #[("href", "x"), ("k", "v")] (.seq #[.text "t", .raw "<b>", .seq #[]])))
#eval toExpr (Html.seq #[]) == mkApp (mkConst ``Html.seq) (mkApp2 (mkConst ``List.toArray [levelZero]) (mkConst ``Html) (mkApp (mkConst ``List.nil [levelZero]) (mkConst ``Html)))
