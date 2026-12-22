import Lean
/-!
spec 023 FR100: a function under metadata is one a beta reduction applies (`Expr.isHeadBetaTargetFn`), as `mvcgen`'s and `mspec`'s tagged
hypotheses have them. slean's `simp` left `(mdata (fun x => b)) a` as it was, so that it "made no progress" where Lean's proves the goal.
-/
open Lean Meta Elab Tactic
/-- `(mdata (fun x => b)) a` for each redex `(fun x => b) a` of the goal. -/
elab "annotate" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' := t.replace fun e => match e with
    | .app (.lam n d b bi) a => some (.app (.mdata (KVMap.empty.insert `tag (.ofBool true)) (.lam n d b bi)) a)
    | _ => none
  replaceMainGoal [← g.replaceTargetDefEq t']
def P (_ _ : Nat) : Prop := True
@[simp] theorem P_iff (a b : Nat) : P a b ↔ True := Iff.rfl
def Q (_ : Prop) (_ : Prop) : Prop := True
@[simp] theorem Q_self (a : Prop) : Q a a ↔ True := Iff.rfl
@[simp] theorem Q_and (a b c : Prop) : Q (a ∧ b) c ↔ Q a (b → c) := by simp [Q]
def E {α : Type} (p q : α → Prop) : Prop := ∀ x, p x → q x
def K (p q : Prop) : Prop := p → q
@[simp] theorem K_true (p : Prop) : K p True ↔ True := by simp [K]
@[simp] theorem K_and (p q r : Prop) : K p (q ∧ r) ↔ K p q ∧ K p r := by simp [K]; exact ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun h x => ⟨h.1 x, h.2 x⟩⟩
set_option pp.mdata true
set_option pp.explicit true
set_option pp.proofs true
theorem t1 (n : Nat) : P ((fun x => x + 0) n) n := by annotate; simp
theorem t2 (n : Nat) (h : n = 1) : K ((fun x => x = 1) n) True := by annotate; simp
theorem t3 (n : Nat) (h : n = 1) : K ((fun x => x = 1) n) (n = 1 ∧ True) := by annotate; simp; annotate; simp [K]
theorem t4 (n : Nat) (h : n = 1) : K ((fun x => x = 1 ∧ x = 1) n) (n = 1) := by annotate; simp_all [K]
theorem t5 (n : Nat) (h : n = 1) : (fun x => x = 1) n := by annotate; simp; exact h
theorem t6 (n : Nat) (h : n = 1) : (fun x => x = 1 ∧ True) n := by annotate; simp [h]
theorem t7 (n : Nat) (h : n = 1) : K ((fun x => x = 1) n) (n = 1) := by annotate; simp only [K]; exact id
theorem t8 (n : Nat) (h : n = 1) : K ((fun x => x = 1) n) (n = 1) := by annotate; dsimp only [K]; exact id
theorem t9 (n : Nat) (h : n = 1) : K ((fun x => x = 1) n) (n = 1) := by annotate; dsimp; annotate; unfold K; exact id
theorem t10 (n : Nat) (h : n = 1) : K ((fun x => x = 1) n) (n = 1 ∧ n = 1) := by annotate; simp only [h, K_and, and_self]; simp [K]
#print t1
#print t2
#print t3
#print t4
#print t5
#print t6
#print t7
#print t8
#print t9
#print t10
