import Lean
/-!
spec 027 FR81: a chain of `n` inequalities has `n * n / 2` paths, and `grind`'s order solver finds each of them, in a time that goes by how many
there are: 400 inequalities take sixteen times as long as 100. (One that goes through a node's whole list for each path takes 64 times as
long.) The goal is closed by the path from the first term to the last one.
-/
open Lean Meta Grind

/-- How long `grind` takes for `x₀ ≤ x₁ → … → xₙ₋₁ ≤ xₙ → x₀ ≤ xₙ`, told in an order that makes the paths in the middle last. -/
def took (n : Nat) : MetaM Nat := do
  let int := mkConst ``Int
  let binders := (Array.range (n + 1)).map fun i => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure int)
  withLocalDeclsD binders fun xs => do
  let steps := (Array.range n).map fun i => if i % 2 == 0 then i else n - (if n % 2 == 0 then 0 else 1) - i
  let props ← steps.mapM fun i => mkAppM ``LE.le #[xs[i]!, xs[i + 1]!]
  withLocalDeclsD (props.map fun p => (`h, fun (_ : Array Expr) => pure p)) fun _ => do
    let goal ← mkFreshExprMVar (← mkAppM ``LE.le #[xs[0]!, xs[n]!])
    let params ← mkDefaultParams { linarith := false, lia := false, ring := false }
    let start ← IO.monoMsNow
    let r ← Grind.main goal.mvarId! params
    let ms := (← IO.monoMsNow) - start
    if r.hasFailed then throwError "not proved"
    return ms

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let (few, many) := (← took 100, ← took 400)
  -- (sixteen times the paths; the 2 s are for a busy machine)
  logInfo (if many ≤ 32 * few + 2000 then "it grows with the paths" else m!"{few} ms, then {many} ms")
