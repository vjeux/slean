module
import all Of.Nested.A
meta import Lean
open Lean Meta
/-! a type whose constructor names what importers don't get -/
run_meta do
  let arrow := Expr.forallE `h (mkConst `Hid) (.bvar 1) .default
  let j (e : Expr) := mkApp (mkConst `J) e
  let ctor : Constructor := { name := `J.mk, type := .forallE `A (.sort 1) (.forallE `a arrow (j (.bvar 1)) .default) .implicit }
  addDecl (.inductDecl [] 1 [{ name := `J, type := .forallE `A (.sort 1) (.sort 1) .default, ctors := [ctor] }] false)
  -- every type has one, since `Hid` is false
  let type := Expr.forallE `A (.sort 1) (j (.bvar 0)) .default
  let value := Expr.lam `A (.sort 1) (mkApp2 (mkConst `J.mk) (.bvar 0) (.lam `h (mkConst `Hid) (mkApp2 (mkConst ``False.elim [1]) (.bvar 1) (.bvar 0)) .default)) .default
  addDecl (.defnDecl { name := `every, levelParams := [], type := type, value := value, hints := .opaque, safety := .safe })
