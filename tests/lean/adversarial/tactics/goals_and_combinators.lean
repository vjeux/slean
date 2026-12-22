import Lean
/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): which goals there are, in which order, under which names.
Every combinator over goals that succeed, fail, close, split or change the state before failing;
cases by tag, by number and by name; what a failing alternative leaves behind; errors recovered or
not; unsolved goals, their messages and places.
-/
open Lean Elab Tactic

/-- Shows every goal with its tag. -/
elab "goals" : tactic => do
  let gs ← getGoals
  let shown ← gs.mapM fun g => do return m!"[{(← g.getTag)}] {← g.withContext do addMessageContextFull (← g.getType)}"
  logInfo (if shown.isEmpty then m!"no goals" else .joinSep shown "\n")
elab "changes_then_fails" : tactic => do
  let g ← getMainGoal
  g.assign (← g.withContext (Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) `changed))
  logInfo "said before failing"
  throwError "fails"
syntax "sometimes" num : tactic
macro_rules | `(tactic| sometimes 0) => `(tactic| trivial)
macro_rules | `(tactic| sometimes 1) => `(tactic| fail "one")
macro_rules | `(tactic| sometimes 2) => `(tactic| skip)

variable (p q r s : Prop)

example (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by refine ⟨?_, ?b, ?_⟩; goals; rotate_left; goals; exact hq; goals; all_goals assumption
example (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by refine ⟨?_, ?_, ?_⟩; rotate_right; goals; rotate_left 2; goals; rotate_right 4; goals; all_goals assumption
example (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?x, ?y, ?z⟩
  case y => goals; exact hq
  case z | x => goals; assumption
example (hp : p) (hq : q) : p ∧ q := by constructor; case right => exact hq; case left => exact hp
example (hp : p) (hq : q) : p ∧ q := by constructor; case wrong => exact hq
example (hp : p) (hq : q) : p ∧ q := by constructor <;> (try exact hp) <;> exact hq
example (hp : p) (hq : q) : p ∧ q := by (constructor <;> try exact hp) <;> goals <;> exact hq
example (hp : p) : p ∧ q := by constructor <;> exact hp
example (hp : p) (hq : q) : p ∧ q := by constructor <;> first | exact hq | exact hp
example (hp : p) (hq : q) : p ∧ q := by constructor; any_goals exact hq; goals; exact hp
example (hp : p) : p ∧ q ∧ p := by refine ⟨?_, ?_, ?_⟩; all_goals try exact hp; goals
example (hp : p) : p ∧ q := by constructor; all_goals exact hp
example (hp : p) : p ∧ q := by constructor; any_goals exact hq
example : True ∧ True := by constructor; all_goals (goals; sometimes 0)
example : True ∧ True := by and_intros <;> (first | sometimes 1 | sometimes 2; goals; trivial)
example : True := by first | sometimes 1 | sometimes 1
example : True := by first | (changes_then_fails) | goals; trivial
example : True := by try changes_then_fails; goals; trivial
example : True := by first | (skip; changes_then_fails) | trivial
example : True := by skip <;> goals <;> trivial <;> goals
example : True := by fail_if_success trivial; trivial
example : True := by fail_if_success sometimes 1; trivial
example : True := by first | done | fail_if_success (skip; done) | trivial
example : True := by fail_if_success (trivial; trivial); goals; trivial
example : True ∧ True := by · constructor; · trivial; · trivial
example : True ∧ True := by · constructor
                            · trivial
example : True ∧ True := by constructor; · trivial
example : True := by · skip
example : True := by trivial; trivial
example : True := by trivial; done
example : True := by skip; done
example : True := by
  · trivial
  · trivial
example : ∃ x : Nat, x = x ∧ x < 5 := by refine ⟨?w, ?_, ?_⟩; goals; case w => exact 3; goals; rfl; decide
example : ∃ x : Nat, x < 5 := by refine ⟨?w, ?_⟩; focus goals; case w => exact 3; decide
example : ∃ x : Nat, x < 5 := by constructor; goals; rotate_left; goals; exact 4; decide
example : ∃ x : Nat, x < 5 := by exists 4
example : ∃ x : Nat, x < 5 := by exists 6
example : ∃ (x y : Nat), x < y := by exists 1, 2
example : True := by repeat trivial
example (n : Nat) : n = n ∧ n = n ∧ n = n := by repeat constructor
example (n : Nat) : n = n ∧ n = n ∧ n = n := by repeat' constructor
example (n : Nat) (h : n = 1) : n = 1 ∧ n = 1 ∧ n = 1 := by repeat1' apply And.intro; all_goals goals; all_goals exact h
example : True := by repeat1' sometimes 1
example (p q : Prop) (hp : p) : p ∨ q := by iterate 2 skip; left; iterate exact hp
example (p q : Prop) (hp : p) : p ∨ q := by right; exact hp
example (p q : Prop) (hp : p) : p ∨ q := by first | (right; exact hp) | (left; goals; exact hp)
example (a b : Nat) (h : a = b) : b = a := by symm; goals; exact h
example (a b : Nat) (h : a = b) : b = a := by symm at h; goals; exact h
example (a b c : Nat) (h : a = b) (h' : b = c) : a = c := by apply Eq.trans; goals; exact h; exact h'
example (a b c : Nat) (h : a = b) (h' : b = c) : a = c := by
  calc a = b := h
    _ = c := by goals; exact h'
example : 1 = 2 := by exfalso; goals; stop trivial; done
example (h : False) : 1 = 2 := by contradiction
example (h : p) (h' : ¬ p) : 1 = 2 := by contradiction
example (h : 0 = 1) : 1 = 2 := by contradiction
example (h : p) : p := by contradiction
example (h : p) : p := by assumption
example (h : p) : q := by assumption
example : True := by
  have h : 1 = 2 := by goals
  trivial
example : True := by
  have h : 1 = 2 := ?later
  goals; trivial
  goals; sorry
example : True := by
  suffices h : 1 = 1 by goals; trivial
  goals; rfl
example : p → q → p := by intro; goals; intro; assumption
example : p → q → p := by intro h _ x; exact h
example : ∀ x : Nat, x = x := by intro (n : Int); rfl
example : ∀ x : Nat × Nat, x = x := by intro (a, b); goals; rfl
example : ∀ x : Nat, x = x := by intros; goals; rfl
example : let x := 5; x = 5 := by intro y; goals; rfl
example (n : Nat) : n + 0 = n := by { goals; rfl }
example : True := by (trivial; done)
example : True := by any_goals (first | done | trivial)
example : True ∧ True := by next => constructor; next => trivial; next => goals; trivial
example (a b : Nat) : a = b → b = a := by next => intro h; next x => exact x
example (hp : p) (hq : q) : p ∧ q := by constructor; · exact wrong; · exact hq
example (hp : p) (hq : q) : p ∧ q := by constructor; exact wrong; exact hq
example : True := by unhygienic intro
example (a : Nat) : a = a ∨ a = 1 := by unhygienic cases a; goals; left; rfl; goals; left; rfl
example : True ∧ True := by
  constructor
  case left => skip
  case right => trivial
example : True ∧ True := by constructor; case' left => skip; goals; all_goals trivial
example (n : Nat) : n = n := by
  match n with
  | 0 => goals; rfl
  | n + 1 => goals; rfl
example (n : Nat) (h : n > 0) : n ≠ 0 := by match n, h with | n + 1, _ => goals; exact Nat.succ_ne_zero n
example : True := by show 1 = 1; trivial
example : 2 = 1 + 1 := by show _ = 2; goals; rfl
example : True := by run_tac do return; trivial
example : True := by set_option pp.all true in goals; open Nat in goals; trivial
