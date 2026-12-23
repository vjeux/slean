import Lean
/-! spec 001 FR5: `evalNat` charges for the terms and instances it looks at. A comparison that
unfolds `shl` evaluates `2 * (2 * …)` again at every step, one term longer each time; Lean
allocates throughout that walk, while slean's engine doesn't. Without the charge, GitHub #6's
shift by `2^40` went on for minutes past stock Lean's limit on v4.37.0.

The question is asked under a tenth more than the allocations stock Lean v4.37.0 makes for it,
where it's answered, and under a tenth of them, where it isn't. -/
open Lean Meta Elab Command Term

/-- What `x` gives when `limit` allocations may be made in it. -/
def under (limit : Nat) (x : MetaM Bool) : MetaM String := do
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      return if ← x then "yes" else "no")
    fun ex => return if ex.isMaxHeartbeat then "timeout" else "error"

elab "#ask " name:str count:num t:term : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars e) fun _ b => do
    let some (_, l, r) := b.eq? | throwError "not an equation: {b}"
    let ask : MetaM Bool := withoutModifyingState do
      modifyThe Meta.State fun s => { s with cache := {} }
      isDefEq l r
    discard ask
    let n := count.getNat
    IO.println s!"{name.getString}: {← under (n + n / 10) ask}, {← under (n / 10) ask}"

set_option maxHeartbeats 0
def shl : Nat → Nat → Nat | n, 0 => n | n, m + 1 => shl (2 * n) m
set_option maxRecDepth 20000 in
#ask "doubled" 1520279 shl 1 400 = shl 2 400
