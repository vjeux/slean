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

/-! A recursor that eliminates into every sort, on a proof `h` of a structure: Lean up to v4.36 leaves it; Lean
v4.37 takes `h` for its constructor applied to its projections (`to_cnstr_when_structure`,
src/kernel/inductive.h). -/

section
variable (a b : Prop) (h : a ∧ b) (i : a ↔ b) (t : True)
#kernel "a conjunction" And.rec (motive := fun _ => Nat) (fun _ _ => 42) h =?= 42
#kernel "an equivalence" Iff.rec (motive := fun _ => Nat) (fun _ _ => 42) i =?= 42
#kernel "`True`" True.rec (motive := fun _ => Nat) 42 t =?= 42
#kernel "another number" And.rec (motive := fun _ => Nat) (fun _ _ => 42) h =?= 43
end
axiom both : True ∧ True
#block "a conjunction" T => And.rec (motive := fun _ => Type) (fun _ _ => (fun _ => Nat) T) both

/-! Lean v4.37 tells such a recursor by its number of universes, one more than those of the first type of its
block; a nested type's has as many as the type of its value. -/
inductive StructLike (α : Type u) where
  | mk : α → StructLike α
inductive Nested : Type where
  | nest : StructLike Nested → Nested
  | other
section
variable (x : StructLike Nested)
#kernel "a nested type's recursor" Nested.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (fun _ _ => 1) 2 (fun _ _ => 42) x =?= 42
end
