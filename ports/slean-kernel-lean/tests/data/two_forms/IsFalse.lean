import Forms
open Lean
/-! The second name of each two is `False`; `D.{u, v}` is `AllFit.{u, v}`, and its two parameters are two such names; and `five` is the number 2^31 + 5 as an object. -/
run_elab do
  for (_, n) in names, i in [0 : names.length] do
    addDecl (prop n [] (mkConst ``False))
    addDecl (thm (.num `isFalse i) (.forallE `h (mkConst n) (mkConst ``False) .default) (.lam `h (mkConst n) (.bvar 0) .default))
  let (u, v) := names.head!
  addDecl (prop `D [u, v] (mkConst ``AllFit [.param u, .param v]))
  addDecl (.defnDecl { name := `five, levelParams := [], type := mkConst ``Nat, value := .lit (.natVal (asObject (2 ^ 31 + 5))), hints := .abbrev, safety := .safe })
theorem notD : ¬ D.{1, 0} := notAllFit
theorem notFive : five ≠ 2147483653 := by decide
