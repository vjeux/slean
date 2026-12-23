import Lean
/-!
# A simproc that asks under other options or local instances

Lean's code that a `simp` call runs asks type class queries of its own, some under another option or
with an instance of its own in scope. Meta's cache has their answers when the call goes on, and the
call's own queries must not take them: an entry holds for the options it read, and for the local
instances in its key.
-/
open Lean Meta Simp

class Good (α : Type) : Prop where
  good : True
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl
instance goodNat : Good Nat := ⟨trivial⟩
instance goodProd (α β : Type) [Good α] [Good β] : Good (α × β) := ⟨trivial⟩
instance goodList (α : Type) [Good α] : Good (List α) := ⟨trivial⟩
def Pair := Nat × Nat

def mark (n : Nat) : Nat := n

/-- `simp only [f_eq]` on `f α 1 + mark 2 + f α 3`, `act` run at `mark`. -/
def go (what : String) (α : Expr) (act : MetaM MessageData) : MetaM Unit := do
  let said ← IO.mkRef m!""
  let step (e : Expr) : SimpM Simp.Step := do
    said.set (← act)
    return .visit { expr := e.appArg! }
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := ({} : Simprocs).addCore #[.const ``mark 1, .star] `step (post := false) (.inl step)
  let ask (n : Nat) := mkApp2 (mkConst ``f) α (mkNatLit n)
  let e := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) (ask 1)
    (mkApp (mkConst ``mark) (mkNatLit 2))) (ask 3)
  let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[procs])
  logInfo m!"{what}: {r.expr}; the simproc found {← said.get}"

def good (α : Expr) : Expr := mkApp (mkConst ``Good) α
def prod (α β : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) α β
def list (α : Expr) : Expr := mkApp (mkConst ``List [0]) α
def nat : Expr := mkConst ``Nat
def found (α : Expr) : MetaM MessageData := do
  try return m!"{(← synthInstance? (good α)).isSome}"
  catch e => return m!"error: {e.toMessageData}"

/-! The type is asked about by the call before the simproc, or by the simproc first (`false`). -/

run_meta
  let α := prod nat (list nat)
  go "maxSize 1" α <| withOptions (·.set `synthInstance.maxSize 1) <| found α
run_meta
  let α := prod nat (prod nat nat)
  go "maxSize 1, another type" α <| withOptions (·.set `synthInstance.maxSize 1) <| found α
run_meta
  let α := list (list nat)
  go "maxHeartbeats 1" α <| withOptions (·.set `synthInstance.maxHeartbeats 1) <| found α
run_meta
  let α := mkConst ``Bool
  go "a local instance" α do
    withLocalDecl `inst .instImplicit (good α) fun _ => found α
run_meta
  let α := mkConst ``String
  go "a local instance, then without" α do
    let a ← withLocalDecl `inst .instImplicit (good α) fun _ => found α
    return m!"{a}, {← found α}"
run_meta
  let α := mkConst ``Pair
  go "another transparency" α do withTransparency .all <| found α
run_meta
  let α := mkConst ``Pair
  go "smart unfolding off" α do withOptions (·.set `smartUnfolding false) <| found α

/-! The same, the simproc's query first: under a binder no query of the call came before. -/

def goFirst (what : String) (α : Expr) (act : MetaM MessageData) : MetaM Unit := do
  let said ← IO.mkRef m!""
  let step (e : Expr) : SimpM Simp.Step := do
    said.set (← act)
    return .visit { expr := e.appArg! }
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := ({} : Simprocs).addCore #[.const ``mark 1, .star] `step (post := false) (.inl step)
  let e := mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``mark) (mkNatLit 2)) (mkApp2 (mkConst ``f) α (mkNatLit 3))
  let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[procs])
  logInfo m!"{what}: {r.expr}; the simproc found {← said.get}"

run_meta
  let α := prod (list nat) nat
  goFirst "maxSize 1 first" α <| withOptions (·.set `synthInstance.maxSize 1) <| found α
run_meta
  let α := prod (list nat) (list nat)
  goFirst "maxHeartbeats 1 first" α <| withOptions (·.set `synthInstance.maxHeartbeats 1) <| found α
run_meta
  let α := mkConst ``Char
  goFirst "a local instance first" α do
    withLocalDecl `inst .instImplicit (good α) fun _ => found α
run_meta
  let α := mkConst ``Pair
  goFirst "another transparency first" α do withTransparency .all <| found α
