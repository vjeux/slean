import Lean

/-! A theorem with a hypothesis such as `∀ x, f (e x) = ?g x`, where only its proof determines `?g`. While `simp` proves it, code of
Lean's runs that compares the two sides, as Mathlib's `field` does, and so gives `?g` its value. The universes of the type of `x`
were determined when the theorem was matched; that code has to see them so. Otherwise it finds the sides different, and `simp`
does without the theorem. -/

open Lean Meta Simp Elab Tactic

opaque mean {α : Type u} (f : α → Nat) : Nat
axiom Semi (α : Type u) (β : Type v) : Type (max u v)
axiom e {α : Type u} {β : Type v} : α × β → Semi α β
axiom mean_equiv {α : Type u} {β : Type v} {f : α → Nat} {g : β → Nat} (e : β → α) (hfg : ∀ x : β, f (e x) = g x) :
    mean f = mean g
axiom mean_e {α : Type u} {β : Type v} {f : Semi α β → Nat} {g : α × β → Nat} (hfg : ∀ x, f (e x) = g x) : mean f = mean g
axiom prod {α : Type u} {β : Type v} (f : α × β → Nat) (n : Nat) : mean f = n

/-- Compares the sides of an equation with a hole in it. -/
simproc_decl compares (_ = _) := fun t => do
  let some (_, a, b) := t.eq? | return .continue
  if t.hasExprMVar then
    let equal ← isDefEq a b
    logInfo m!"a simproc: {equal}"
  return .continue

/-- Looks at the type of what `e` is applied to. -/
dsimproc_decl looks (e _) := fun t => do
  let type ← inferType t.appArg!
  logInfo m!"a dsimproc: {← isTypeCorrect type}, {← inferType type}"
  return .continue

/-- A tactic for hypotheses, as `field_simp` and `positivity` have them. -/
syntax "by_comparing" : tactic
elab_rules : tactic | `(tactic| by_comparing) => withMainContext do
  let (xs, g) ← (← getMainGoal).intros
  g.withContext do
    for x in xs do logInfo m!"a discharger: {← isTypeCorrect (← x.getType)}"
    let some (_, a, b) := (← g.getType').eq? | throwError "no equation"
    unless ← isDefEq a b do throwError "not equal"
    g.assign (← mkEqRefl a)
  replaceMainGoal []

set_option linter.unusedSimpArgs false

theorem before (f : Semi Nat Nat → Nat) : mean f = 3 := by simp [↓mean_equiv e, compares, prod _ 3]
theorem after (f : Semi Nat Nat → Nat) : mean f = 3 := by simp [mean_equiv e, compares, prod _ 3]
theorem only (f : Semi Nat Nat → Nat) : mean f = 3 := by simp only [↓mean_equiv e, compares, prod _ 3, implies_true]
theorem all (f : Semi Nat Nat → Nat) : mean f = 3 := by simp_all [↓mean_equiv e, compares, prod _ 3]
theorem at_h (f : Semi Nat Nat → Nat) (h : mean f = 3 → False) : False := by simp [↓mean_equiv e, compares, prod _ 3] at h
theorem named (f : Semi Nat Nat → Nat) : mean f = 3 := by simp [↓mean_e, compares, prod _ 3]
theorem dsimprocs (f : Semi Nat Nat → Nat) : mean f = 3 := by simp [↓mean_equiv e, looks, prod _ 3]
theorem dischargers (f : Semi Nat Nat → Nat) : mean f = 3 := by
  simp (disch := by_comparing) only [↓mean_equiv e, prod _ 3]
theorem universes (α : Type u) (β : Type v) (f : Semi α β → Nat) : mean f = 3 := by
  simp [↓mean_equiv e, compares]
  trace_state
  exact prod _ 3
theorem without (f : Semi Nat Nat → Nat) : mean f = 3 := by simp [↓mean_equiv e, prod _ 3]
