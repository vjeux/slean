-- min-lean: 4.36.0 (Lean has an HTML syntax since then)
import Lean
open Lean
/-!
spec 002 FR17: the derived `ToExpr Html` (`instToExprHtml.toExpr`) against the original: each
constructor applied to its fields' expressions, the arrays as `List.toArray` of `List.cons` chains,
hashes included.
-/
#eval toExpr (Html.element "div" #[("class", "a"), ("id", "b")] (.seq #[.text "x", .raw "<br>", .element "p" #[] (.seq #[])]))
#eval (toExpr (Html.text "t")).hash
#eval (toExpr (Html.seq #[Html.text "a", Html.raw "b"]))
#eval (toExpr (Html.element "div" #[("class", "a")] (.text "c"))).hash
#eval toExpr (Html.element "e" #[] (.raw ""))
