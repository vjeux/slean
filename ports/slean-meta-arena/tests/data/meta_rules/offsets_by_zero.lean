import Lean

/-!
From v4.37.0 on, `isConstructorApp'?` and `constructorApp'?` (src/Lean/Meta/CtorRecognizer.lean) reduce an offset by 0
(`0 + 0`, `x + 0`) as any other term. Before, they took it for no constructor application.
-/

open Lean Meta Elab Command Term

/-- The constructor `Meta` sees in `term`, and what `simp only` and `injection` do with `term = 1`. -/
def ask (what : String) (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← term
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let seen := (← isConstructorApp'? term).map (·.name)
  let taken := (← constructorApp'? term).map fun (c, args) => (c.name, args.size)
  let closed (tac : Syntax) : TermElabM String := withoutModifyingState do
    withLocalDeclD `h (← mkEq term (mkNatLit 1)) fun _ => do
      let goal ← mkFreshExprMVar (Lean.mkConst ``False)
      try
        let left ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
        return if left.isEmpty then "closes the goal" else "leaves a goal"
      catch _ => return "fails"
  IO.println s!"{what}: {seen}, {taken}; `simp only` {← closed (← `(tactic| simp only at h))}; {
    ""}`injection` {← closed (← `(tactic| injection h))}"

axiom x : Nat

#eval ask "0 + 0" (do elabTerm (← `((0 + 0 : Nat))) none)
#eval ask "0 + 1" (do elabTerm (← `((0 + 1 : Nat))) none)
#eval ask "x + 0" (do elabTerm (← `((x + 0 : Nat))) none)
#eval ask "x + 2" (do elabTerm (← `((x + 2 : Nat))) none)
#eval ask "(0 + 0) + 0" (do elabTerm (← `(((0 + 0) + 0 : Nat))) none)
#eval ask "x" (do elabTerm (← `((x : Nat))) none)
