import Lean
open Lean Meta Elab Tactic

/-! The axioms that `Meta` tried to unfold, which `set_option diagnostics true` counts (spec 027 FR27, spec 023
FR105): in Meta's own questions, and in those that a tactic asks. -/

axiom ax (n : Nat) : Nat
axiom p : Nat → Prop
axiom h (n : Nat) : p n
noncomputable def f (n : Nat) : Nat := ax n
noncomputable def g (n : Nat) : Nat := f n + ax (n + 1)

set_option diagnostics true
set_option diagnostics.threshold 1000

def counted : MetaM String := do
  let axioms := (← get).diag.unfoldAxiomCounter.toList.toArray.qsort fun (a, _) (b, _) => a.toString < b.toString
  return toString axioms

def ask (what : String) (k : MetaM Unit) : MetaM Unit := withoutModifyingState do
  modify fun s => { s with diag := {} }
  try k catch _ => IO.println s!"{what} fails"
  IO.println s!"{what}: {← counted}"

run_meta do
  let one := mkNatLit 1
  let two := mkNatLit 2
  let e := .app (mkConst ``ax) one
  for (name, t) in [("ax", e), ("f", .app (mkConst ``f) one), ("g", .app (mkConst ``g) one)] do
    ask s!"whnf {name}" do discard <| whnf t
    ask s!"whnfR {name}" do discard <| whnfR t
    ask s!"whnfD {name}" do discard <| whnfD t
    ask s!"isDefEq {name} 2" do discard <| isDefEq t two
    ask s!"isDefEq 2 {name}" do discard <| isDefEq two t
    ask s!"isDefEq {name} ({name} + 0)" do discard <| isDefEq t (mkNatAdd t (mkNatLit 0))
    ask s!"kabstract {name}" do discard <| kabstract (mkNatAdd t two) t
    ask s!"evalNat {name}" do discard <| evalNat t
    ask s!"decide {name} = 2" do
      discard <| whnfD (mkApp2 (mkConst ``Decidable.decide) (← mkEq t two) (mkApp2 (mkConst ``instDecidableEqNat) t two))

/-- what `t` adds to the counts, whether it fails or not -/
elab "count " s:str t:tactic : tactic => do
  modifyThe Meta.State fun s => { s with diag := {} }
  let s := s.getString
  try evalTactic t catch _ => logInfo m!"{s} fails"
  logInfo m!"{s}: {← counted}"

example : ax 1 = 2 := by count "simp" simp; sorry
example : f 1 = 2 := by count "simp [f]" simp [f]; sorry
example : g 1 = 2 := by count "simp [f, g]" simp [f, g]; sorry
example : f 1 = 2 := by count "simp only [f]" simp only [f]; sorry
example : f 1 = 2 := by count "dsimp only [f]" dsimp only [f]; sorry
example : f 1 = 2 := by count "simp only []" simp only []; sorry
example (e : ax 1 = 2) : f 1 = 2 := by count "simp [f, e]" simp [f, e]
example (e : ax 1 = 2) : f 1 = 2 := by count "simp_all [f]" simp_all [f]
example (e : ax 1 = 2) (e' : 2 = 3) : f 1 = 3 := by count "simp +contextual" simp +contextual [f, e, e']
example : f 1 = f 1 + 0 := by count "rfl" rfl
example : ax 1 = 2 := by count "decide" decide; sorry
example (e : ax 1 = 2) : f 1 = 2 := by count "rw" rw [f, e]
example (e : ax 1 = 2) : f 1 = 2 := by count "exact" exact e
example (e : ax 1 = 2) : f 1 = 2 := by count "omega" omega
example : p (ax 1) := by count "apply" apply h
example : p (f 1) := by count "simp with an axiom of its own" simp [h]
example (k : p (ax 1)) : p (f 1) := by count "simpa" simpa [f] using k
example (n : Nat) (k : ax n = n) : f n + 0 = n := by count "simp under a hypothesis" simp [f, k]
example : (fun n => f n) = ax := by count "simp under a binder" simp [f]; sorry
example (k : ∀ n, p (ax n) → ax n = 1) : f 1 = 1 := by count "a side condition" simp [f, k, h]

set_option diagnostics.threshold 0 in
example : f 1 = 2 := by simp [f]
