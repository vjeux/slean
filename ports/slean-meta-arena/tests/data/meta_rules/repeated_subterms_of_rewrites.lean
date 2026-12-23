import Lean

/-!
From v4.37.0 on, `kabstract` (src/Lean/Meta/KAbstract.lean) looks into a subterm that had no match once, until a match
changes what is known of metavariables. Before, it did so at each place the subterm is at.
-/

open Lean Meta Elab Command Term

opaque f : Nat → Nat
opaque g : Nat → Nat → Nat → Nat
axiom a : Nat
axiom b : Nat

/-- How often `kabstract term pattern` compares a subterm with the pattern, and how many it abstracts. -/
def ask (term pattern : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← instantiateMVars (← term)
  let pattern ← instantiateMVars (← pattern)
  let before := (← getTraces).size
  let abstracted ← withOptions (·.setBool `trace.Meta.isDefEq true) (kabstract term pattern)
  let new := (← getTraces).toArray.drop before
  modifyTraces fun _ => {}
  let abstracted := abstracted.foldlM (init := 0) (fun n e => if e.isBVar then some (n + 1) else some n) |>.get!
  IO.println s!"{← ppExpr pattern} in {← ppExpr term}: compared {new.size} times, {abstracted} abstracted"

#eval ask (do elabTerm (← `(g (f a) (f a) (f a))) none) (do elabTerm (← `(f b)) none)
#eval ask (do elabTerm (← `(g (f a) (f b) (f a))) none) (do elabTerm (← `(f b)) none)
#eval ask (do elabTerm (← `(g (f b) (f b) (f b))) none) (do elabTerm (← `(f b)) none)
#eval ask (do elabTerm (← `(g (f a) (g (f a) 1 (f a)) (g (f a) 1 (f a)))) none) (do elabTerm (← `(f b)) none)
