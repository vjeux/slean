-- Regression test for spec 027 FR20 / Lean/Meta/ExprDefEq.lean (`mkLambdaFVarsWithLetDeps`):
-- When `processAssignment` abstracts `[x₀, a]` where `x₀` is a foreign FVar from the tactic
-- local context, a `let` declaration (`L'`) sits after `x₀`, and `a` is a native FVar opened
-- under a binder (`fun a => ?F' x₀ a`), `lctx_slice_between` must include both foreign and
-- open native FVars instead of returning `None` and declining `isDefEq`
-- (`Mathlib.Analysis.Calculus.ContDiff.Convolution:83`).

opaque P : (Nat → Nat) → Nat → Prop

axiom lemma_param {F' : Nat → Nat → Nat} {x₀ : Nat}
    (h : ∀ a, F' x₀ a = F' x₀ a) :
    P (fun a => F' x₀ a) x₀

theorem convolution_like (f : Nat → Nat) (x₀ : Nat) :
    let L' : Nat → Nat := fun n => f n + 1
    P (fun t => L' (x₀ + t)) x₀ := by
  intro L'
  apply lemma_param (x₀ := x₀)
  intro a
  rfl
