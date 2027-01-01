import Words
open Lean
/-! Each `D.i.{u}` is `AllFit.{u, 0}`. To Lean it has no `u` in it, so that `D.i.{0}` is `AllFit.{u, 0}` as it stands, and that's how each `wrong.i` comes to be right. -/
run_elab do
  for lie in liars, i in [0 : liars.length] do
    addDecl (prop (.num `D i) lie)
    let d := mkConst (.num `D i) [.zero]
    addDecl (thm (.num `wrong i) [`u] (.forallE `h d (allFit' u) .default) (.lam `h d (.bvar 0) .default))
-- (and one that says what it is)
run_elab addDecl (prop `usual (allFit' u))
