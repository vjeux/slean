import Lean

/-!
From v4.37.0 on, `simp` drops a proof that the domain `p` of `∀ h : p, q h` is `p` (`simpForall` of
src/Lean/Meta/Tactic/Simp/Main.lean). Before, it wrote a cast along that proof into `q h`.
-/

open Lean Meta Elab Command Term

axiom p : Prop
axiom q : p → Prop
axiom r : Prop

/-- Says that `p` is `p`, with a proof. -/
simproc_decl sameP (p) := fun e => return .done { expr := e, proof? := some (← mkEqRefl e) }

/-- Whether `simp only [sameP]` leaves `term` as it is. -/
def ask (what : String) (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← instantiateMVars (← term)
  let ctx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let simprocs ← ({} : Simprocs).add ``sameP (post := true)
  let answer ← tryCatchRuntimeEx (do
      let (r, _) ← simp term ctx #[simprocs]
      return s!"{if r.expr == term then "left as it is" else "changed"}, {
        if r.proof?.isSome then "with" else "without"} a proof")
    fun _ => return "fails"
  IO.println s!"{what}: {answer}"

#eval ask "∀ h : p, q h" (do elabTerm (← `(∀ h : p, q h)) none)
#eval ask "p → r" (do elabTerm (← `(p → r)) none)
