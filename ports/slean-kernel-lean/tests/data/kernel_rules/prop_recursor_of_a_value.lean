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

/-! A recursor that eliminates only into `Prop`, on a value `x` that is no proof (GitHub #33): Lean up to v4.36
takes `x` for `S.mk x.1`; Lean v4.37 leaves it (`to_cnstr_when_structure`, src/kernel/inductive.h). -/

set_option genInjectivity false in
set_option genSizeOf false in
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive S (α : Sort u) : Sort u where
  | mk (a : α) : S α
set_option genInjectivity false in
set_option genSizeOf false in
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive S2 (α β : Sort u) : Sort u where
  | mk (a : α) (b : β) : S2 α β

abbrev Q := Quot (fun _ _ : True => True)
/-- `x`, once the proof `q` reduces to a constructor. -/
abbrev out {γ : Sort v} (x : γ) (q : Q) : γ := Quot.lift (fun _ : True => x) (fun _ _ _ => rfl) q
abbrev viaRec (s : S.{1} Nat) : Q := S.rec (motive := fun _ => Q) (fun _ => Quot.mk _ trivial) s

section
variable (s : S.{1} Nat) (p : S2.{1} Nat Bool) (α : Sort u) (x : S.{u} α) (f : Nat → S.{1} Nat)
#kernel "a value" out 42 (viaRec s) =?= 42
#kernel "a constructor" out 42 (viaRec (S.mk 0)) =?= 42
#kernel "a function's value" out 42 (viaRec (f 0)) =?= 42
#kernel "a value of two fields" out 42 (S2.rec (motive := fun _ => Q) (fun _ _ => Quot.mk _ trivial) p) =?= 42
#kernel "a value of any sort" out 42 (S.rec (motive := fun _ => Q) (fun _ => Quot.mk _ trivial) x) =?= 42
#kernel "another number" out 42 (viaRec s) =?= 43
end
opaque s0 : S.{1} Nat := S.mk 0
#block "a value" T => out ((fun _ => Nat) T) (viaRec s0)
#block "a constructor" T' => out ((fun _ => Nat) T') (viaRec (S.mk 0))
