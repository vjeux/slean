import Lean

/-!
spec 027 FR43: under `diagnostics`, a type class resolution's unfolding counts include those of
the functions' information it computes (`getFunInfo` reduces `outParam` in a binder's type), which
Meta computes again for each instantiation with universe metavariables (`checkFunInfoCache`), and a
`simp`'s those of the reductions Meta's `whnf` cache misses (`isProof` of an operator), not those
the engine's own caches kept from a function's information. The counts are reference Lean's.
-/

open Lean Meta

def showDiag (what : String) (x : MetaM MessageData) : MetaM Unit := do
  let s0 := (← getThe Meta.State).diag
  modifyThe Meta.State fun s => { s with diag := {} }
  let r ← try x catch _ => pure "threw"
  let l := (← getThe Meta.State).diag.unfoldCounter.toList.map fun (n, k) => s!"{n}={k}"
  logInfo m!"{what}: {l.toArray.qsort (· < ·)} {r}"
  modifyThe Meta.State fun s => { s with diag := s0 }

set_option diagnostics true
set_option diagnostics.threshold 100000

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let list := mkApp (mkConst ``List [.zero]) nat
  let ask (t : Expr) : MetaM MessageData := do
    match ← synthInstance? t with
    | some r => return m!"{r}"
    | none => return "none"
  let hadd (a : Expr) (u : Level) : MetaM Expr := do
    let c ← mkFreshExprMVar (mkSort (.succ u))
    return mkApp3 (mkConst ``HAdd [.zero, .zero, u]) a nat c
  for i in [1, 2] do
    showDiag s!"HAdd Nat Nat ?c, {i}" do ask (← hadd nat .zero)
    showDiag s!"HAdd.\{0, 0, ?u} Nat Nat ?c, {i}" do ask (← hadd nat (← mkFreshLevelMVar))
    showDiag s!"HAdd ?a Nat ?c, {i}" do ask (← hadd (← mkFreshExprMVar (mkSort .one)) .zero)
    showDiag s!"GetElem, {i}" do
      let v ← mkFreshExprMVar (mkSort .one)
      let d ← mkFreshExprMVar (← mkArrow list (← mkArrow nat (mkSort .zero)))
      ask (mkApp4 (mkConst ``GetElem [.zero, .zero, .zero]) list nat v d)
    showDiag s!"Membership, {i}" do
      ask (mkApp2 (mkConst ``Membership [.zero, .zero]) (← mkFreshExprMVar (mkSort .one)) list)
  let sum := mkNatAdd (mkNatLit 3) (mkNatLit 0)
  let ctx ← Simp.mkContext
  for i in [1, 2] do
    showDiag s!"simp, {i}" do return m!"{(← Meta.simp sum ctx).1.expr}"
    showDiag s!"dsimp, {i}" do return m!"{(← Meta.dsimp sum ctx).1}"
