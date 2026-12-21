import Lean
open Lean Meta

/-!
spec 023 FR96: what the native engine keeps of its nested resolutions' answers between questions
holds for the Meta state they were found in, told by an entry of its resolution cache, the object
itself, and not by an entry for the same query, which another state has too.

Two Meta states name their free variables alike: `x₁ x₂ : Type`, and a local instance `i`, of
`CG x₁` in the first and of `CG x₂` in the second. Each has answered `Key`, the second on
another thread (an elaboration task's work, which this thread goes on from). `CG.val x₂ ?inst =?= 3`
makes the engine resolve `?inst : CG x₂` itself: nothing in the first, `i` in the second.
-/

class CG (α : Type) where
  val : Nat

/-- `x` run on another thread, from this Meta state, which goes on from where it ended. -/
def onOtherThread (x : MetaM Unit) : MetaM Unit := do
  let task ← IO.asTask (prio := .dedicated) <|
    ((x.run (← read) (← get)).run (← readThe Core.Context) (← getThe Core.State)).toIO
      fun _ => IO.userError "the other thread threw"
  match task.get with
  | .ok ((_, s), cs) =>
    set s
    set cs
  | .error e => throwError "{e}"

class Key where

instance : Key where

def askKey : MetaM Unit :=
  discard <| synthInstance (mkConst ``Key)

/-- In a Meta state of its own, whose names are the other's: whether `CG.val x₂ ?inst =?= 3`, with
`i := ⟨3⟩ : CG xₖ`. -/
def resolves (k : Nat) (before : MetaM Unit) : MetaM Bool := do
  let saved ← getThe Core.State
  modifyThe Core.State fun s => { s with ngen := { namePrefix := `_test, idx := 1 } }
  let act : MetaM Bool := do
    before
    withLocalDeclD `x₁ (mkSort .one) fun x₁ => do
    withLocalDeclD `x₂ (mkSort .one) fun x₂ => do
    let xk := if k == 1 then x₁ else x₂
    withLetDecl `i (mkApp (mkConst ``CG) xk) (mkApp2 (mkConst ``CG.mk) xk (mkRawNatLit 3)) fun _ => do
      let inst ← mkFreshExprMVar (mkApp (mkConst ``CG) x₂) .synthetic
      isDefEq (mkApp2 (mkConst ``CG.val) x₂ inst) (mkRawNatLit 3)
  let r ← act.run'
  set saved
  return r

#eval show MetaM Unit from do
  IO.println s!"i : CG x₁, CG x₂ resolves: {← resolves 1 askKey}"
  IO.println s!"i : CG x₂, CG x₂ resolves: {← resolves 2 (onOtherThread askKey)}"
