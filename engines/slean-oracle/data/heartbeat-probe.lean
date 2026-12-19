import Lean
open Lean Elab Command Meta

/-!
Heartbeat probe by slean's runtime track: each `#hb t` elaborates the term `t` (elaboration,
synthetic metavariables, instantiation, type inference, `whnf` of the type, `reduce`) and logs
the heartbeats it took (`IO.getNumHeartbeats` around it). Runs unmodified on the release; a
sharp reproducer of per-command heartbeat differences between the release, a patched build and
slean.
-/

elab "#hb " t:term : command => do
  let h0 ← IO.getNumHeartbeats
  liftTermElabM do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ty ← inferType e
    let _ ← whnf ty
    let _ ← reduce e
    pure ()
  let h1 ← IO.getNumHeartbeats
  logInfo m!"heartbeats: {h1 - h0}"

#hb (fun x : Nat => x + 1) 2
#hb [1, 2, 3].map (· * 2)
#hb (List.range 10).foldl (· + ·) 0
#hb toString ((1 : Int) + 2 * 3, "a", [some 1, none])
#hb (#[1, 2, 3] : Array Nat).size
