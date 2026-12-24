import Lean

/-!
spec 027 FR20: the number of a generated name has no limit, as in Lean. A metaprogram moves the generator to and past
`2^64`; the metavariables that `isDefEq` makes there, and the variables that `simp` opens under a binder, as a simproc of the
user's sees them, have names of their own, with stock Lean's numbers.
(From `2^64` on, each metavariable that a question made had been called `_uniq.18446744073709551615`, and `simp`'s
variables were numbered from 0 again, as the file's first ones are.)
-/

open Lean Meta

/-- The number of a generated name, less `2^64` or `2^200` where it's past it. -/
def shown : Name → String
  | .num _ i =>
    if i ≥ 2 ^ 200 then s!"2^200 + {i - 2 ^ 200}" else if i ≥ 2 ^ 64 then s!"2^64 + {i - 2 ^ 64}" else s!"2^64 - {2 ^ 64 - i}"
  | n => s!"{n}"

def moveTo (i : Nat) : CoreM Unit := modify fun s => { s with ngen := { s.ngen with idx := i } }

/-- `?m =?= Nat.succ ?n`, where `?n` may name one variable more: Lean makes another metavariable for it. -/
def narrowed : MetaM Name := do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  withLocalDeclD `x (mkConst ``Nat) fun _ => do
    let n ← mkFreshExprMVar (mkConst ``Nat)
    unless ← isDefEq m (mkApp (mkConst ``Nat.succ) n) do throwError "not equal"
    return (← instantiateMVars n).mvarId!.name

run_meta do
  for start in [2 ^ 64 - 6, 2 ^ 64 + 5, 2 ^ 200] do
    moveTo start
    let mut names := #[]
    for _ in [0:4] do names := names.push (← narrowed)
    logInfo m!"{names.map shown}, then {shown (← mkFreshId)}"

/-- Says which variable is in the term it's asked about. -/
simproc_decl seen (Nat.succ _) := fun e => do
  if let some x := e.find? (·.isFVar) then logInfo m!"simp's variable: {shown x.fvarId!.name}"
  return .continue

run_meta do
  for start in [2 ^ 64 - 2, 2 ^ 64 + 5, 2 ^ 200] do
    moveTo start
    let under := mkLambda `y .default (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) (.bvar 0))
    let e := mkLambda `x .default (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkApp under (.bvar 0)))
    let simprocs ← Simp.SimprocsArray.add #[] ``seen false
    let (r, _) ← simp e (← Simp.mkContext { beta := false }) simprocs
    logInfo m!"{r.expr}, then {shown (← mkFreshId)}"

/-- An instance's universe metavariables, and those that an equation of two universes leaves. -/
run_meta do
  for start in [2 ^ 64 - 2, 2 ^ 64 + 5, 2 ^ 200] do
    moveTo start
    let mut names := #[]
    for _ in [0:3] do
      let (u, v) := (← mkFreshLevelMVar, ← mkFreshLevelMVar)
      discard <| isLevelDefEq (.max u v) (.succ v)
      discard <| synthInstance? (mkApp (mkConst ``Inhabited [.succ .zero]) (mkConst ``Nat))
      names := names.push (shown (← mkFreshId))
    logInfo m!"{names}"
