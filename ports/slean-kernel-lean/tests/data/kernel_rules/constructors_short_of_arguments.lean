import Lean
open Lean Meta Elab Command Term
universe u v
set_option linter.all false

/-- `#kernel "…" a =?= b`: whether the kernel takes the two terms for one, asked both ways. -/
elab "#kernel " what:str a:term " =?= " b:term : command => runTermElabM fun _ => do
  let a ← elabTerm a none
  let b ← elabTermEnsuringType b (← inferType a)
  synthesizeSyntheticMVarsNoPostponing
  let (a, b) := (← instantiateMVars a, ← instantiateMVars b)
  let ask (a b : Expr) : MetaM String := do
    match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
    | .ok true => return "equal"
    | .ok false => return "different"
    | .error .deterministicTimeout => return "timeout"
    | .error .deepRecursion => return "deep recursion"
    | .error _ => return "error"
  IO.println s!"{what.getString}: {← ask a b}, {← ask b a}"

/-- `#block "…" T => t`: whether the kernel takes `inductive T | mk (x : t)`, where `t` names `T` in a place that
is gone once `t` is reduced. -/
elab "#block " what:str T:ident " => " t:term : command => runTermElabM fun _ => do
  let type := mkSort 1
  let field ← withLocalDeclD T.getId type fun v => do
    let e ← elabTermEnsuringType t type
    synthesizeSyntheticMVarsNoPostponing
    return (← instantiateMVars e).replaceFVar v (.const T.getId [])
  let mk ← mkArrow field (.const T.getId [])
  let decl : Declaration := .inductDecl [] 0 [{ name := T.getId, type, ctors := [{ name := T.getId ++ `mk, type := mk }] }] false
  let answer := match (← getEnv).toKernelEnv.addDecl {} decl with
    | .ok _ => "accept"
    | .error (.other m) => s!"refuse ({m})"
    | .error _ => "refuse"
  IO.println s!"{what.getString}, in an inductive type: {answer}"

/-! A function against a constructor that lacks arguments (GitHub #22): Lean v4.37 gives both the missing ones and
compares the fields; Lean up to v4.36 takes them for different (`try_eta_struct_core`,
src/kernel/type_checker.cpp). -/

structure Marked (α : Type) where
  value : α
  mark : True
structure Marks (p q : Prop) : Type where
  first : p
  second : q
structure Box where
  value : Bool
section
variable (f : True → Marked Nat) (g : True → True → Marks True True) (g' : True → Marks True True) (b : Bool → Box) (t : True)
#kernel "the last one is missing" f =?= Marked.mk (f trivial).value
#kernel "the field is another" f =?= Marked.mk 3
#kernel "both are missing" g =?= Marks.mk
#kernel "one of two is missing" g' =?= Marks.mk t
#kernel "the field is what the function takes" b =?= Box.mk
#kernel "none is missing" f t =?= Marked.mk (f trivial).value t
end
