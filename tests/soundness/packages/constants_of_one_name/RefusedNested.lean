module
public import Of.Nested.B
meta import Lean
-- says: (kernel) 'Hid' can be two constants: the module Of.Nested.B names one that it doesn't hand on, and this file has one. If it's the same one, `public import` the module that declares it in Of.Nested.B
open Lean Meta
/-! A type nested through another module's, whose constructor names what isn't handed on. -/
public inductive Hid : Prop where | intro
run_meta addDecl (.inductDecl [] 0 [{ name := `T, type := .sort 1, ctors := [{ name := `T.mk, type := .forallE `a (mkApp (mkConst `J) (mkConst `T)) (mkConst `T) .default }] }] false)
run_meta do
  let false_ := mkConst ``False
  let t := mkConst `T
  let jt := mkApp (mkConst `J) t
  let m1 := Expr.lam `x t false_ .default
  let m2 := Expr.lam `x jt false_ .default
  let h1 := Expr.lam `x jt (.lam `ih false_ (.bvar 0) .default) .default
  let h2 := Expr.lam `f (.forallE `h (mkConst `Hid) t .default) (.lam `ih (.forallE `h (mkConst `Hid) false_ .default) (.app (.bvar 0) (mkConst `Hid.intro)) .default) .default
  let v := mkAppN (mkConst `T.rec [0]) #[m1, m2, h1, h2, mkApp (mkConst `T.mk) (mkApp (mkConst `every) t)]
  addDecl (.thmDecl { name := `bad, levelParams := [], type := false_, value := v })
