import Lean
/-!
spec 023 FR79: lines that the native engine left out or worded otherwise: why a constant's `congr_simp` theorem can't be made; the
postponed universe constraints of a comparison (`processPostponed`); the operations on numerals that a reduction carries out; a
metavariable's name, which belongs to the last one of that name that there still is; and what a question asked by name, as `whnf`,
asks inside.
-/
open Lean Meta

set_option linter.unusedVariables false

universe u v
axiom S : Nat → Prop
def pr (a : Type u) (b : Type v) : Type (max v u) := PProd a b

set_option trace.congr.thm true in
structure Two (A B : Nat) where
  x : Nat
  h : True

section
set_option trace.Meta.Tactic.simp.discharge true
example (h : ∀ a, S a → S 3) : S 3 := by first | simp only [h] | exact sorry
example (h : ∀ a b, S a → S b → S 3) (h1 : S 1) : S 3 := by first | simp only [h] | exact sorry
example (h : ∀ a b, S (a + b) → S (a * b)) : S (2 * 3) := by first | simp only [h] | exact sorry
end

section
set_option trace.Meta.isDefEq.whnf.reduceBinOp true
example (n : Nat) (h : n = 2 ^ 3 * 4 - 1) : n = 31 := h
example : 2 ^ 10 % 7 = 2 := rfl
example : Nat.gcd 12 18 + Nat.land 5 6 = 10 := rfl
example (x : Nat) : x + 2 * 3 = x + 6 := rfl
example : 5 <<< 3 = 40 := by decide
example : Nat.beq 3 (1 + 2) = true := rfl
end

/-- What `k` answers and traces of universe levels. -/
def shown (what : String) (k : MetaM Bool) : MetaM Unit := withoutModifyingState do
  let o := (← getOptions).setBool `trace.Meta.isLevelDefEq true |>.setBool `trace.Meta.isLevelDefEq.postponed true
  let r ← withOptions (fun _ => o) k
  IO.println s!"## {what}: {r}"
  for t in ← getTraces do IO.println (← t.msg.toString)
  resetTraceState

run_meta do
  let (u, v) := (mkLevelParam `u, mkLevelParam `v)
  let (l, m) := (← mkFreshLevelMVar, ← mkFreshLevelMVar)
  let max := mkLevelMax
  let arrow (l m : Level) := mkForall `a .default (mkSort l) (mkSort m)
  shown "one that stays" <| isDefEq (mkSort (max u v)) (mkSort (max v l))
  shown "one that's solved later" <| isDefEq (arrow (max u l) l) (arrow (max v u) v)
  shown "one that's refused later" <| isDefEq (arrow (max u l) l) (arrow v v)
  shown "two" <| isDefEq (arrow (max u l) (max v m)) (arrow (max m v) (max l u))
  for approx in [true, false] do
    shown s!"none may stay, {approx}" <| withConfig ({ · with univApprox := approx }) do
      let r ← isLevelDefEq (max u l) (max v m)
      return r && (← processPostponed (mayPostpone := false))

run_meta do
  let nat := mkConst ``Nat
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  let (three, sum) := (mkNatLit 3, mkNatAdd (mkNatLit 1) (mkNatLit 2))
  let h ← mkFreshExprMVar (eq three sum) (userName := `h)
  let motive := mkLambda `x .default nat (mkLambda `h .default (eq three (mkBVar 0)) nat)
  let e := mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, three, motive, mkNatLit 5, sum, h]
  let ask (what : String) (k : MetaM (Option Expr)) : MetaM Unit := withoutModifyingState do
    let classes := [`Meta.isDefEq, `Meta.isDefEq.whnf.reduceBinOp]
    let r ← withOptions (fun o => classes.foldl (fun o c => o.setBool (`trace ++ c) true) o) k
    IO.println s!"## {what}: {← r.mapM fun r => ppExpr r}"
    for t in ← getTraces do IO.println (← t.msg.toString)
    resetTraceState
  ask "whnf" (whnf e)
  ask "whnfCore" (whnfCore e)
  ask "reduceRecMatcher?" (reduceRecMatcher? e)
  ask "whnf of a sum" (whnf (mkNatAdd (mkNatLit 2) (mkNatLit 4)))
  ask "unfoldDefinition?" (unfoldDefinition? (mkNatAdd (mkNatLit 2) (mkNatLit 4)))
