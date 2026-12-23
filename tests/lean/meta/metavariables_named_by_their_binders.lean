import Lean

/-! A metavariable has the name of the binder that it stands for: a theorem's argument in `simp` and `rw`, one that `mkAppM` finds.
Whoever prints one sees it. -/

open Lean Meta Elab Tactic
universe u v

/-! ## In `simp`: its traces, and what a simproc, a discharger and a tactic see -/

axiom Q : Prop
axiom P (m : Nat) : Prop
axiom T (thing other : Nat) (h : P thing) (h' : other = 0) : Q = True
opaque mean {α : Type u} (f : α → Nat) : Nat
axiom mean_e {α : Type u} {β : Type v} {f : α → Nat} {given : β → Nat} (e : β → α) (h : ∀ x, f (e x) = given x) : mean f = mean given
simproc_decl prints (P _) := fun e => do
  logInfo m!"{e}, {(← e.appArg!.mvarId!.getDecl).userName}"
  return .continue
simproc_decl printsEq (_ = _) := fun e => do
  if e.hasExprMVar then logInfo m!"{e}"
  return .continue
set_option linter.unusedSimpArgs false
example : Q := by simp only [T, prints, printsEq]
example (f : Nat → Nat) : mean f = 3 := by simp only [mean_e Nat.succ, printsEq]; sorry
elab "prints" : tactic => do logInfo m!"{← getMainGoal}"
example : Q := by simp (disch := prints) only [T]
example (f : Nat → Nat) : mean f = 3 := by simp (disch := prints) only [mean_e Nat.succ]
section
set_option trace.Meta.Tactic.simp true
example (h : ∀ n, P n) : Q := by simp only [T, h]
example (a b : Nat) (h : a ≤ b) : a < b + 1 := by simp only [Nat.lt_add_one_iff, h]
example (a b : Nat) : a + 0 + b = b + a := by simp [Nat.add_comm]
end

/-! ## In `rw` -/

example (f : Nat → Nat) : mean f = 3 := by rw [mean_e Nat.succ]
example (f : Nat → Nat) : mean f = 3 := by rw [mean_e]
example (a b : Nat) : a + b = 0 := by rw [Nat.mul_comm]
example (a b : Nat) : a = b := by rw [show ∀ first second : Nat, first = second from fun _ _ => sorry]
theorem given_name (n want : Nat) (h : n < want) : n = want - 1 := sorry
example (a : Nat) : a = 1 := by rw [given_name a]
example (a : Nat) : a = 1 := by rw [given_name]
example (a : Nat) : a = 1 := by rw [given_name a, given_name]; trace_state; all_goals sorry
section
set_option trace.Meta.isDefEq true
example (a b : Nat) : a + b = b := by rw [Nat.add_comm]; sorry
end

/-! ## In `mkAppM` and `mkAppOptM` -/

run_meta do
  let shows (x : MetaM Expr) : MetaM Unit := do
    try logInfo m!"{← x}" catch e => logInfo m!"{e.toMessageData}"
  let a := mkNatLit 1
  shows <| mkAppM ``Eq #[a, mkConst ``Nat]
  shows <| mkAppM ``List.nil #[]
  shows <| mkAppM ``congrArg #[a]
  shows <| mkAppOptM ``List.nil #[none]
  shows <| mkAppOptM ``Prod.mk #[none, none, some a, none]
  shows <| mkAppOptM ``HAdd.hAdd #[none, none, none, none, some a, some a]
  shows <| mkAppM ``Decidable.decide #[mkConst ``Q]
  shows <| mkAppM ``mean_e #[mkConst ``Nat.succ]
  withOptions (fun o => (o.setBool `trace.Meta.isDefEq true)) do shows <| mkAppM ``Eq.trans #[← mkEqRefl a, ← mkEqRefl a]
  withLocalDeclD `x (mkConst ``Nat) fun x => shows <| mkAppM ``mean_e #[← mkLambdaFVars #[x] x]

/-! ## Elsewhere -/

example (f : Nat → Nat) : mean f = 3 := by apply Eq.trans; trace_state; all_goals sorry
example (f : Nat → Nat) : mean f = 3 := by refine (mean_e Nat.succ ?hyp).trans ?_; trace_state; all_goals sorry
example (f : Nat → Nat) : mean f = 3 := by conv => lhs; rw [mean_e Nat.succ (given := f)]
                                           trace_state; all_goals sorry
example : ∃ n, n = 3 ∧ P n := by constructor; trace_state; all_goals sorry
example (a b c : Nat) (h : ∀ x, x = b → a = c) : a = c := by simp [h]
example (a b c : Nat) (h : ∀ x, x = b → a = c) : a = c := by rw [h]; trace_state; all_goals sorry
