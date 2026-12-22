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

/-! A recursor on a proof (GitHub #25): Lean up to v4.36 reduces the proof to find a constructor; Lean v4.37 takes
it as it stands (`inductive_reduce_rec`, src/kernel/inductive.h). -/

def acc0 : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 fun _ h => h.elim
theorem acc1 : Acc (fun _ _ : Nat => False) 0 := Acc.intro 0 fun _ h => h.elim
section
variable (h : ∀ y, False → Acc (fun _ _ : Nat => False) y)
#kernel "a constructor" Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 42) (Acc.intro (r := fun _ _ : Nat => False) 0 h) =?= 42
#kernel "a definition" Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 42) acc0 =?= 42
#kernel "a theorem" Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 42) acc1 =?= 42
#kernel "a redex" Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 42) ((fun a => a) (Acc.intro (r := fun _ _ : Nat => False) 0 h)) =?= 42
#kernel "a projection" Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 42) (And.intro (Acc.intro (r := fun _ _ : Nat => False) 0 h) trivial).1 =?= 42
end
#block "a definition" T => Acc.rec (motive := fun _ _ => Type) (fun _ _ _ => (fun _ => Nat) T) acc0
#block "a constructor" T' => Acc.rec (motive := fun _ _ => Type) (fun _ _ _ => (fun _ => Nat) T') (Acc.intro (r := fun _ _ : Nat => False) 0 fun _ h => h.elim)
