import Lean
/-!
spec 023 FR79: a variable that a binder opens has the name in a trace that `Meta`'s generator gave it, as a raw trace shows: those
of `isDefEq`, of a type class search and of `simp`.
-/
open Lean Meta

axiom f : Nat → Nat → Nat
axiom f_zero (x : Nat) : f x 0 = x
class C (n : Nat) where
class D (n m : Nat) where
instance (n m : Nat) : D n m := ⟨⟩
instance (n : Nat) [∀ m : Nat, D m n] : C n := ⟨⟩

/-- What `k` traces, raw. -/
def shown (what : String) (k : MetaM Unit) : MetaM Unit :=
  withoutModifyingState do
    resetTraceState
    let classes := [`Meta.isDefEq, `Meta.isDefEq.assign, `Meta.synthInstance, `Meta.Tactic.simp, `Debug.Meta.Tactic.simp]
    let set (o : Options) : Options := classes.foldl (fun o c => o.setBool (`trace ++ c) true) o
    withOptions (fun o => (set o).setBool `pp.raw true |>.set `pp.raw.maxDepth 1000) do
      k
      IO.println s!"## {what}"
      for t in ← getTraces do
        IO.println (← t.msg.toString)
    resetTraceState

run_meta do
  let nat := mkConst ``Nat
  let f := mkApp2 (mkConst ``f)
  let under (y : Nat) := mkLambda `x .default nat (f (mkBVar 0) (mkRawNatLit y))
  shown "a function" do discard <| isDefEq (under 1) (under 2)
  shown "one in another" do
    let two := mkLambda `x .default nat (f (mkBVar 1) (mkBVar 0))
    discard <| isDefEq (mkLambda `y .default nat (under 1)) (mkLambda `y .default nat two)
  shown "a type class search" do discard <| synthInstance? (mkApp (mkConst ``C) (mkRawNatLit 3))
  shown "one under a binder" do discard <| synthInstance? (mkForall `k .default nat (mkApp (mkConst ``C) (mkBVar 0)))
  shown "simp" do
    let s ← ({} : SimpTheorems).addConst ``f_zero
    let ctx ← Simp.mkContext {} (simpTheorems := #[s]) (congrTheorems := {})
    discard <| simp (mkLambda `x .default nat (f (mkBVar 0) (mkNatLit 0))) ctx
