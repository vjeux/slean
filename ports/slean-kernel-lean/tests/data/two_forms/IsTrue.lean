import Forms
open Lean
/-! The first name of each two is `True`, and so is `usual`. -/
run_elab do
  for (n, _) in names, i in [0 : names.length] do
    addDecl (prop n [] (mkConst ``True))
    addDecl (thm (.num `isTrue i) (mkConst n) (mkConst ``True.intro))
  addDecl (prop usual [] (mkConst ``True))
