import Lean
/-!
spec 023 FR79: how a node of the trace ends, by the application that `mkAppM` made (one with a `sorry` that the elaborator put there
is a failure) and by an exception in a type class search; the step by which a universe level gets a predecessor; and terms whose
metavariables are shown as they are.
-/
open Lean Meta

/-- What `k` traces in these classes. Nothing that it assigns stays. -/
def shown (classes : List Name) (what : String) (k : MetaM Unit) (more : Options → Options := id) : MetaM Unit :=
  withoutModifyingState do
    resetTraceState
    withOptions (fun o => more <| classes.foldl (fun o c => o.setBool (`trace ++ c) true) o) do
      tryCatchRuntimeEx (do k; IO.println what) fun e => do IO.println s!"{what}: error: {← e.toMessageData.toString}"
    for t in ← getTraces do
      IO.println (← t.msg.toString)
    resetTraceState

/-! ## `mkAppM` -/

run_meta do
  let nat := mkConst ``Nat
  let app := shown [`Meta.appBuilder]
  app "a `sorry` of the elaborator's" do discard <| mkAppM ``Nat.succ #[← mkSorry nat true]
  app "one of the user's" do discard <| mkAppM ``Nat.succ #[← mkSorry nat false]
  app "one in a type" do discard <| mkAppM ``id #[← mkSorry (← mkSorry (mkSort 1) true) false]
  app "with some of its arguments" do discard <| mkAppOptM ``HAdd.hAdd #[nat, none, none, none, ← mkSorry nat true, mkNatLit 1]
  app "one that has no instance" do discard <| mkAppM ``Add.add #[mkConst ``True.intro, mkConst ``True.intro]

/-! ## A type class search -/

class A (n : Nat) where
class B (n : Nat) where
instance [B n] : A n where
instance : B 3 where
class C (n : Nat) where
class D (n : Nat) where
instance [C n] : D n where
instance : C n where
class E (n : Nat) where
  x : Nat
instance [C n] : E n := ⟨5⟩

run_meta do
  let a := mkApp (mkConst ``A)
  let search := shown [`Meta.synthInstance, `Meta.isDefEq]
  search "found" do discard <| synthInstance? (a (mkNatLit 3))
  search "not found" do discard <| synthInstance? (a (mkNatLit 4))
  let n ← mkFreshExprMVar (mkConst ``Nat) (userName := `n)
  search "stuck" do discard <| synthInstance? (a n)
  search "of no class" do discard <| synthInstance? (mkConst ``Nat)
  search "of no class, under a binder" do
    let nat := mkConst ``Nat
    discard <| synthInstance? <| mkForall `n .default nat (mkApp3 (mkConst ``Eq [1]) nat (mkBVar 0) (mkBVar 0))
  search "of a sort" do discard <| synthInstance? (mkSort 1)
  withLocalDeclD `α (mkSort 1) fun α => search "of a variable" do discard <| synthInstance? α
  let within (left : Nat) (k : MetaM Unit) := withTheReader Core.Context (fun c => { c with currRecDepth := c.maxRecDepth - left }) k
  for left in [1, 2, 3] do
    search s!"with {left} calls left" <| within left do
      discard <| synthInstance? (mkApp (mkConst ``D) (mkNatLit left))
  let shown := shown [`Meta.synthInstance, `Meta.synthPending, `Meta.isDefEq]
  for left in [2, 3, 4, 5, 6, 7] do
    shown s!"in a unification, with {left} calls left" do
      let n := mkNatLit left
      let i ← mkFreshExprMVar (mkApp (mkConst ``E) n) .synthetic
      within left do discard <| isDefEq (mkApp2 (mkConst ``E.x) n i) (mkNatLit 5)

/-! ## A universe level's predecessor -/

run_meta do
  let level := shown [`Meta.isLevelDefEq, `Meta.isLevelDefEq.step]
  let u ← mkFreshLevelMVar
  level "of a metavariable" do discard <| decLevel? u
  level "of one in a `max`" do discard <| decLevel? (mkLevelMax u (mkLevelSucc .zero))
  level "of a type" do
    let α ← mkFreshExprMVar (mkSort (← mkFreshLevelMVar))
    discard <| getDecLevel α

/-! ## Metavariables as they are -/

run_meta do
  let nat := mkConst ``Nat
  let m ← mkFreshExprMVar nat (userName := `m)
  let n ← mkFreshExprMVar nat (userName := `n)
  let asTheyAre (o : Options) := o.setBool `pp.instantiateMVars false
  let k : MetaM Unit := do
    discard <| isDefEq m (mkNatLit 3)
    discard <| isDefEq (mkNatAdd m n) (mkNatAdd (mkNatLit 3) (mkNatLit 4))
    discard <| synthInstance? (mkApp (mkConst ``A) m)
  shown [`Meta.isDefEq, `Meta.isDefEq.assign, `Meta.synthInstance] "with their values" k
  shown [`Meta.isDefEq, `Meta.isDefEq.assign, `Meta.synthInstance] "as they are" k asTheyAre
