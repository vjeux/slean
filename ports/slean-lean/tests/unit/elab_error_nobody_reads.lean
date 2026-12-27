import Lean
/-! spec 023 FR135: how long a chain of twelve lists takes that are tried again and again, counted in walks through all constants. -/
open Lean Elab Term

inductive Stmt where
  | one (n : Nat)

def ms (x : TermElabM Unit) : TermElabM Nat := do
  let t ← IO.monoMsNow
  x
  return (← IO.monoMsNow) - t

run_elab
  let list ← `([.one 1])
  let chain ← (List.range 11).foldlM (fun t _ => `($t ++ $list)) list
  -- Somebody reads this error: its hint is a walk through all constants.
  let read := do
    let t ← `(.one 1)
    try discard <| withoutPostponing <| withoutErrToSorry <| elabTerm t none
    catch ex => if (← ex.toMessageData.toString).contains "Stmt.one" then return
    throwError "there's no hint"
  read
  let walks ← ms do for _ in 0...10 do read
  if walks < 20 then throwError "ten walks through all constants took {walks} ms: is that one?"
  -- 132 tries here end with an error that nobody reads.
  let tries ← ms do discard <| elabTermAndSynthesize (← `(($chain : List Stmt))) none
  unless tries < 2 * walks do throwError "132 tries took {tries} ms, ten walks {walks}"
