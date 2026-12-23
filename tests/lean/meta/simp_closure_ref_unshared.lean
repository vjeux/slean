import Lean
/-! spec 027 FR27: a reference cell that a closure `simp` runs writes holds its value alone, as in
Lean, so that the value changes in place. When the native `simp` kept the old value of every cell a
closure wrote, each call that added to an array copied all of it. `dbgTraceIfShared` prints a line
where the array has a second owner. -/
open Lean Meta Simp

/-- Adds one element to `r`'s array at each call. -/
def visit (r : IO.Ref (Array Nat)) (_ : Expr) : MetaM Unit :=
  r.modify fun a => (dbgTraceIfShared "the array has a second owner" a).push 0

def simpWith (methods : Methods) (e : Expr) : MetaM Expr := do
  let ctx ← mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Simp.main e ctx (methods := methods)).1.expr

/-- `fun x y : Nat => x + 0 + 2 = x - y + y`, whose right side needs `y ≤ x` to simplify. -/
def term : MetaM Expr :=
  withLocalDeclsDND #[(`x, mkConst ``Nat), (`y, mkConst ``Nat)] fun v => do
    let lhs ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[v[0]!, mkNatLit 0], mkNatLit 2]
    let rhs ← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[v[0]!, v[1]!], v[1]!]
    mkLambdaFVars v (← mkEq lhs rhs)

run_meta do
  let e ← term
  -- (An array of a size known only here: the compiler shares a constant one.)
  let new : MetaM (IO.Ref (Array Nat)) := do IO.mkRef (Array.replicate (← getEnv).header.moduleNames.size 0)
  let added (r : IO.Ref (Array Nat)) := return (← r.get).size - (← getEnv).header.moduleNames.size
  -- `pre` and `post`, which call the closure for each term, and once more in the next call.
  let r ← new
  let step : Simproc := fun e => do visit r e; return .continue
  logInfo m!"{← simpWith { pre := step, post := step } e}, {← added r} added"
  -- Twice in one call.
  let r ← new
  let twice : Simproc := fun e => do visit r e; visit r e; return .continue
  logInfo m!"{← simpWith { post := twice } e}, {← added r} added"
  -- The discharger.
  let r ← new
  let discharge (h : Expr) : SimpM (Option Expr) := do visit r h; return none
  logInfo m!"{← simpWith (mkMethods #[] discharge (wellBehavedDischarge := false)) e}, {← added r} added"
  -- `simp` in a closure of `simp`, both writing one cell.
  let r ← new
  let inner : Simproc := fun e => do visit r e; return .continue
  let outer : Simproc := fun e => do
    visit r e
    if e.isAppOf ``Eq then discard <| simpWith { post := inner } e
    visit r e
    return .continue
  logInfo m!"{← simpWith { pre := outer } e}, {← added r} added"
