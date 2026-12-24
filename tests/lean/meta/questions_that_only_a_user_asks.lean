import Lean
/-!
spec 027 FR20, FR27: questions that no code of Lean's asks, but a user's can: about a metavariable that the context doesn't
declare, or with a theorem that states no equation. Lean answers, or throws an error of its own.
-/
open Lean Meta

def said (k : MetaM String) : MetaM String :=
  tryCatchRuntimeEx k fun e => return s!"error: {(← e.toMessageData.toString)}"

def nobodys : MVarId := { name := `nobody }

axiom a : Nat
axiom b : Nat
axiom f : Nat → Nat → Nat
axiom le : a ≤ b
axiom same : a = b
axiom iff : (a = b) ↔ True

/-! ## A metavariable that isn't declared -/

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  let show' (k : MetaM Bool) : MetaM Unit := do
    let r ← said do
      let r ← k
      return s!"{r}, then {← ppExpr (← instantiateMVars (mkMVar nobodys))}"
    IO.println r
  let known ← mkFreshExprMVar (mkConst ``Nat)
  let m := mkMVar nobodys
  let deep := mkConst ``f
  show' <| withoutModifyingState <| nobodys.checkedAssign x
  show' <| withoutModifyingState <| nobodys.checkedAssign known
  show' <| withoutModifyingState <| nobodys.checkedAssign (mkConst ``a)
  show' <| withoutModifyingState <| isDefEq m (mkConst ``a)
  show' <| withoutModifyingState <| isDefEq (mkConst ``a) m
  show' <| withoutModifyingState <| isDefEq m m
  show' <| withoutModifyingState <| isDefEq known m
  show' <| withoutModifyingState <| isDefEq m known
  show' <| withoutModifyingState <| isDefEq (mkApp m x) (mkApp m (mkConst ``a))
  show' <| withoutModifyingState <| isDefEq (mkApp m x) (mkApp2 m x x)
  show' <| withoutModifyingState <| isDefEq (mkApp m x) (mkApp known x)
  show' <| withoutModifyingState <| isDefEq (mkApp2 deep m x) (mkApp2 deep x m)
  show' <| withoutModifyingState <| isDefEq (mkLambda `y .default (mkConst ``Nat) (mkApp m (mkBVar 0))) (mkConst ``Nat.succ)

/-! ## One that has a value -/

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  let m ← mkFreshExprMVar (mkConst ``Nat) (userName := `m)
  let n ← mkFreshExprMVar (mkConst ``Nat) (userName := `n)
  for (first, second) in [(mkConst ``a, mkConst ``b), (mkConst ``a, x), (n, mkNatAdd n x), (mkConst ``a, mkNatAdd m x), (n, m)] do
    withoutModifyingState do
      let r1 ← m.mvarId!.checkedAssign first
      let s1 ← ppExpr (← instantiateMVars (mkNatAdd m m))
      let r2 ← m.mvarId!.checkedAssign second
      IO.println s!"{r1} {s1}, then {r2} {← said do return s!"{← ppExpr (← instantiateMVars (mkNatAdd m m))}"}, {← isDefEq m (mkConst ``b)}"

/-! ## Theorems that state no equation -/

run_meta do
  let ctx ← Simp.mkContext {} (simpTheorems := #[{}])
  let try' (e proof : Expr) : MetaM Unit := do
    let thm : SimpTheorem := { proof, rfl := false, origin := .other `it }
    let r ← said do
      let (some r, _) ← Simp.SimpM.run ctx (k := Simp.tryTheorem? e thm) | return "none"
      return s!"{r.expr} by {r.proof?}"
    IO.println r
  try' (mkConst ``a) (mkConst ``same)
  try' (mkConst ``a) (mkConst ``le)
  try' (mkConst ``b) (mkConst ``le)
  try' (mkNatEq (mkConst ``a) (mkConst ``b)) (mkConst ``iff)
  try' (mkConst ``a) (mkConst ``True.intro)
  try' (mkConst ``a) (mkConst ``Nat.zero)
  try' (mkNatAdd (mkConst ``a) (mkConst ``b)) (mkApp (mkConst ``Nat.succ_ne_self) (mkConst ``a))
  let congr (thm : Name) : MetaM Unit := do
    let congrTheorems : SimpCongrTheorems := addSimpCongrTheoremEntry {} { theoremName := thm, funName := ``f, hypothesesPos := #[], priority := 1000 }
    let ctx ← Simp.mkContext {} (simpTheorems := #[← ({} : SimpTheorems).addConst ``same]) congrTheorems
    let e := mkApp2 (mkConst ``f) (mkConst ``a) (mkConst ``a)
    IO.println (← said do return s!"{← ppExpr (← simp e ctx).1.expr}")
  congr ``True.intro
  congr ``le
  congr ``iff
