import Lean

/-! The equations of a definition by structural recursion are proved by calling `simp` until nothing changes. Under a `let`
whose value is used below binders of other names, `simp` gave back the same term with those names and called it changed, so
the proof went round until the heartbeats ran out. -/

inductive Run (first : Nat) : Nat → Type where
  | nil : Run first first
  | snoc {middle last : Nat} (pre : Run first middle) (step : List Nat) : Run first last

def scan (v high : Nat) {x : Nat} : {y : Nat} → Run x y → Bool × Nat
  | _, .nil => (false, 0)
  | _, .snoc (middle := m) pre step =>
    let before := scan v high pre
    (before.1 || step.any (· == v),
      if (before.1 = true ∨ step.any (· == v) = true) ∧ m ≤ high + 1 then before.2 + v else before.2)

#check @scan.eq_1
#check @scan.eq_2
theorem scan_nil (v high x : Nat) : (scan v high (.nil : Run x x)).1 = false := by simp [scan]
theorem scan_snoc (v high x m l : Nat) (pre : Run x m) (step : List Nat) (h : (scan v high pre).1 = true) :
    (scan v high (.snoc (last := l) pre step)).1 = true := by simp [scan, h]
theorem scan_unfold (v high x : Nat) : (scan v high (.nil : Run x x)).2 = 0 := by unfold scan; rfl

/-- Two chains, one in the other, and a value with such a function in it. -/
def scan2 (v : Nat) {x : Nat} : {y : Nat} → Run x y → List Nat → Bool × Nat
  | _, .nil, _ => (false, 0)
  | _, .snoc (middle := m) pre step, more =>
    let before := scan2 v pre (step.map (fun a => a + v))
    let seen := step.any (fun b => b == v)
    if (before.1 = true ∨ step.any (fun c => c == v) = true) ∧ m ≤ v then
      let after := more.map (fun d => d + v)
      (seen, before.2 + after.length + (more.map (fun e => e + v)).length)
    else before
#check @scan2.eq_2

/-! Each `simp` tells the truth about it: it makes no progress. -/
open Lean Meta Elab Tactic in
elab "rounds" : tactic => do
  let mut g ← getMainGoal
  let ctx ← Simp.mkContext {} (congrTheorems := ← getSimpCongrTheorems)
  for i in [0:5] do
    match ← simpTargetStar g ctx (simprocs := {}) with
    | (.closed, _) => logInfo m!"closed in round {i}"; replaceMainGoal []; return
    | (.noChange, _) => logInfo m!"nothing changes in round {i}"; replaceMainGoal [g]; return
    | (.modified g', _) => g := g'
  logInfo "it always changes"; replaceMainGoal [g]
axiom P : Bool × Nat → Prop
set_option linter.unusedVariables false in
example (f : Bool × Nat) (v high m : Nat) (step : List Nat) (hf : P (f.1, 0)) : (let before := f
    P (before.1 || step.any (· == v),
      if (before.1 = true ∨ step.any (· == v) = true) ∧ m ≤ high + 1 then before.2 + v else before.2)) := by
  rounds
  sorry
