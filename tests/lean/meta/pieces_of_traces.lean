import Lean
/-!
spec 023 FR119: what the native engine traces is made of the pieces that Lean's messages have, the empty ones too: `isDefEq`'s lines
and its cache's, a type class search, `mkAppM`, `subst` and `simp`, whose theorems are named with their priority.
-/
open Lean Meta

/-- The pieces of a message. -/
partial def shape : MessageData → String
  | .compose a b => s!"[{shape a} {shape b}]"
  | .ofFormatWithInfos f => (repr (toString f.fmt)).pretty
  | .tagged n a => s!"(tagged {n} {shape a})"
  | .nest n a => s!"(nest {n} {shape a})"
  | .group a => s!"(group {shape a})"
  | .withContext _ a | .withNamingContext _ a => shape a
  | .trace d a kids => s!"{d.cls} {shape a}\n{String.join (kids.toList.map shape)}"
  | .ofGoal _ => "goal"
  | .ofLazy .. => "lazy"
  | _ => "other"

abbrev classes : List Name :=
  [`Meta.isDefEq, `Meta.isDefEq.cache, `Meta.isDefEq.eta.struct, `Meta.isDefEq.assign.outOfScopeFVar,
    `Meta.isDefEq.assign.occursCheck, `Meta.isLevelDefEq, `Meta.isLevelDefEq.step, `Meta.synthInstance, `Meta.synthInstance.cache,
    `Meta.synthPending, `Meta.appBuilder, `Meta.Tactic.simp, `Debug.Meta.Tactic.simp, `Meta.Tactic.subst, `congr.thm]

/-- What `k` traces. -/
def shown (what : String) (k : MetaM Unit) : MetaM Unit :=
  withoutModifyingState do
    resetTraceState
    IO.println s!"## {what}"
    withOptions (fun o => classes.foldl (fun o c => o.setBool (`trace ++ c) true) o) do
      try k catch e => IO.println s!"error: {shape e.toMessageData}"
    for t in ← getTraces do IO.println (shape t.msg)
    resetTraceState

axiom f : Nat → Nat
axiom g : Nat → Nat → Nat
axiom P : Nat → Prop
axiom f_eq (x : Nat) (h : P x) : f x = x
@[simp 2000] axiom g_eq (x y : Nat) : g x (f y) = g y x
axiom g_comm (x y : Nat) : g x y = g y x
-- (Its constructor's congruence theorem can't be made yet.)
set_option trace.congr.thm true in
structure S (A B : Nat) where
  x : Nat
  h : True
def dep (n : Nat) (h : n = n) (β : Nat → Type) [Inhabited (β n)] : Nat := 3

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  let nat := mkConst ``Nat
  let f := mkApp (mkConst ``f)
  let g := mkApp2 (mkConst ``g)
  let eq := mkApp3 (mkConst ``Eq [1]) nat
  let m ← mkFreshExprMVar nat (userName := `m)
  shown "an assignment" do discard <| isDefEq (g m y) (g x y)
  shown "one that's refused" do discard <| isDefEq m (f m)
  shown "the cache" do discard <| isDefEq (g x (mkNatAdd y (mkNatLit 1))) (g x (mkNatAdd y (mkNatLit 2)))
  shown "universes" do discard <| isDefEq (mkSort (← mkFreshLevelMVar)) (mkSort (mkLevelMax (← mkFreshLevelMVar) levelOne))
  shown "a type class search" do discard <| synthInstance? (← mkAppM ``Decidable #[mkAnd (eq x y) (mkConst ``True)])
  shown "an application" do discard <| mkAppM ``HAdd.hAdd #[x, y]
  shown "one that fails" do discard <| mkAppM ``HAdd.hAdd #[x, mkConst ``True.intro]
  shown "a congruence theorem" do discard <| mkCongrSimp? (mkConst ``dep)
  let simp (e : Expr) (thms : List Name) (cfg : Simp.Config := {}) := do
    let mut s ← getSimpTheorems
    for t in thms do s ← s.addConst t (prio := 77)
    let ctx ← Simp.mkContext cfg (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
    discard <| Meta.simp e ctx (simprocs := #[← Simp.getSimprocs])
  shown "simp" do simp (g x (f y)) []
  shown "one that permutes" do simp (g x y) [``g_comm]
  shown "one that needs a proof" do simp (f x) [``f_eq]
  shown "under hypotheses" do simp (← mkArrow (mkApp (mkConst ``P) x) (eq (f x) x)) [``f_eq] { contextual := true }
  shown "a constructor without a congruence theorem of its own" do
    let s := mkApp4 (mkConst ``S.mk) x y (mkNatAdd x (mkNatLit 0)) (mkConst ``True.intro)
    simp (mkApp3 (mkConst ``S.x) x y s) [] { proj := false, congrConsts := true }
  let β := mkLambda `n .default nat nat
  let d := mkApp4 (mkConst ``dep) (mkNatAdd x (mkNatLit 0)) (mkApp2 (mkConst ``rfl [1]) nat x) β (mkConst ``instInhabitedNat)
  shown "a constant's congruence theorem" do simp d []
