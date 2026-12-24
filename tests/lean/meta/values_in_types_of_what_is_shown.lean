import Lean
/-!
spec 023 FR79, spec 027 FR41: what a trace or an exception shows is printed by the types of its parts: `a.x` for `S.x a` where the
type of `a` is `S`. So the values that metavariables in the types of variables and of other metavariables had there belong to it,
those that the question gave them too, and not the ones that they got later or that were taken back.
-/
open Lean Meta

structure S where
  x : Nat
  f : {n : Nat} → Nat → Nat

axiom P : Nat → Prop

/-- What `k` traces and throws. -/
def shown (what : String) (k : MetaM Unit) : MetaM Unit :=
  withoutModifyingState do
    resetTraceState
    withOptions (fun o => o.setBool `trace.Meta.isDefEq true) do
      try k; IO.println s!"## {what}" catch e => IO.println s!"## {what}: error: {← e.toMessageData.toString}"
    for t in ← getTraces do
      IO.println (← t.msg.toString)
    resetTraceState

run_meta do
  let nat := mkConst ``Nat
  let s := mkConst ``S
  let x (e : Expr) := mkApp (mkConst ``S.x) e
  let p (e : Expr) := mkApp (mkConst ``P) e
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  let is (t u : Expr) := mkApp3 (mkConst ``Eq [2]) (mkSort 1) t u
  let and := mkApp2 (mkConst ``And)
  let one := mkNatLit 1
  let α ← mkFreshExprMVar (mkSort 1) (userName := `α)
  let m ← mkFreshExprMVar α (userName := `m)
  let q ← mkFreshExprMVar (mkSort 0) (userName := `q)
  let k ← mkFreshExprMVar nat (userName := `k)
  withLocalDeclD `a α fun a => do
    shown "a variable's type" do discard <| isDefEq (and (is α s) q) (and (is s s) (eq (x a) one))
    shown "before it has a value" do discard <| isDefEq (and q (is α s)) (and (eq (x a) one) (is s s))
    shown "a metavariable's type" do discard <| isDefEq (and (is α s) (eq (x m) (x a))) (and (is s s) (eq (x m) one))
    shown "one that was taken back" do
      discard <| isDefEq (mkApp2 (mkConst ``Or) (is α s) (eq (x a) (x m))) (mkApp2 (mkConst ``Or) (is s nat) (eq (x m) one))
      discard <| isDefEq (eq (x m) (x a)) (eq (x a) one)
    shown "a variable of a binder" do
      let under (t p : Expr) := mkLambda `z .default t (and p (eq (x (mkBVar 0)) (x a)))
      discard <| isDefEq (under α (is α s)) (under α (is s nat))
    shown "in an exception" do discard <| isDefEq (and (is α s) (p k)) (and (is s s) (p (mkApp (x a) (mkNatLit 3))))
    shown "in one over a type" do
      discard <| isDefEq (and (is α s) (is (← mkFreshExprMVar (mkSort 1)) nat)) (and (is s s) (is (mkApp (x a) one) nat))
    shown "in one of another question" do
      discard <| isDefEq α s
      discard <| mkAppM ``P #[mkApp (x a) (mkNatLit 3)]
  let φ ← mkFreshExprMVar (mkSort 1) (userName := `φ)
  let fn := mkForall `n .implicit nat (mkForall `k .default nat nat)
  let g3 (g : Expr) := eq (mkApp2 g (mkNatLit 3) (mkNatLit 4)) one
  withLocalDeclD `g φ fun g => do
    shown "a function with an implicit argument" do discard <| isDefEq (and (is φ fn) q) (and (is fn fn) (g3 g))
    shown "not known to be one" do discard <| isDefEq q (g3 g)
  let u ← mkFreshLevelMVar
  let β ← mkFreshExprMVar (mkSort (mkLevelSucc u)) (userName := `β)
  withLocalDeclD `b β fun b => do
    shown "a universe's" do
      let id2 := mkApp2 (mkConst ``id [mkLevelSucc u]) β b
      discard <| isDefEq (and (mkApp3 (mkConst ``Eq [mkLevelSucc (mkLevelSucc u)]) (mkSort (mkLevelSucc u)) β β) (mkApp3 (mkConst ``Eq [mkLevelSucc u]) β id2 b)) (and (is s s) (eq one one))
