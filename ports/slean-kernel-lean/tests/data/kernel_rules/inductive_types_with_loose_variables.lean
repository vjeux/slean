import Lean
open Lean Meta
set_option linter.all false

/-! A variable no binder binds, in an inductive declaration: Lean v4.37 looks for one before anything else
(`environment::add_inductive`, src/kernel/inductive.cpp). -/

run_meta do
  let type := mkSort 1
  let ask (what : String) (type ctor : Expr) : MetaM Unit := do
    let decl := .inductDecl [] 0 [{ name := `T, type, ctors := [{ name := `T.mk, type := ctor }] }] false
    let answer := match (← getEnv).toKernelEnv.addDecl {} decl with
      | .ok _ => "accept"
      | .error (.other m) => s!"refuse ({m})"
      | .error _ => "refuse"
    IO.println s!"{what}: {answer}"
  let t := mkConst `T
  let nat := mkConst ``Nat
  let list := Expr.app (mkConst ``List [0])
  ask "none" type (.forallE `x nat t .default)
  ask "in a field's type" type (.forallE `x (list (.bvar 0)) t .default)
  ask "in a constructor's result" type (.app (.lam `x nat t .default) (.bvar 3))
  ask "beside a nested occurrence" type (.forallE `x (list (.app (.lam `y nat t .default) (.bvar 0))) t .default)
  ask "in the type's own type" (.forallE `x (.bvar 0) type .default) (.app t nat)
