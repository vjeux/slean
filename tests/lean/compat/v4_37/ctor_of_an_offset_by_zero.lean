import Lean
open Lean Meta Elab Term

/-! Since v4.37.0 `constructorApp'?` and `isConstructorApp'?` go on where a term is an offset by 0, such as `0 + 0`, and look at the
term and at what it reduces to (`src/Lean/Meta/CtorRecognizer.lean`); v4.36.0 answers that it's no constructor application. `simp`'s
`reduceCtorEq`, `injection`, `cases` and `contradiction` ask them. -/

def say (e : TermElabM Expr) : TermElabM Unit := do
  let e ← instantiateMVars (← e)
  let c ← constructorApp'? e
  let i ← isConstructorApp'? e
  logInfo m!"{e}: {c.map fun (v, args) => (v.name, args)} {i.map (·.name)}"

run_elab do say (elabTermAndSynthesize (← `((0 + 0 : Nat))) none)
run_elab do say (elabTermAndSynthesize (← `((3 + 0 : Nat))) none)
run_elab do say (elabTermAndSynthesize (← `((0 + 1 : Nat))) none)
run_elab do say (elabTermAndSynthesize (← `((Nat.zero + 0 : Nat))) none)

example (h : (0 + 0 : Nat) = 1) : False := by simp only [reduceCtorEq] at h
example (h : (3 + 0 : Nat) = 0) : False := by simp only [reduceCtorEq] at h
example (h : some (0 + 0) = some (1 : Nat)) : False := by simp only [Option.some.injEq, reduceCtorEq] at h
example (n : Nat) (h : (0 + 0 : Nat) = n + 1) : False := by simp only [reduceCtorEq] at h
-- (no constructor on the left)
example (n : Nat) (h : (n + 0 : Nat) = n + 1) : False := by simp only [reduceCtorEq] at h
example (n : Nat) : (0 + 0 : Nat) ≠ n + 1 := by simp only [ne_eq, reduceCtorEq, not_false_eq_true]
example (h : (0 + 0 : Nat) = 1) : False := by injection h
example (n : Nat) (h : (0 + 0 : Nat) = n + 1) : False := by injection h
example (n : Nat) (h : (0 + 0 : Nat) = n + 1) : False := by contradiction
example (n : Nat) (h : (0 + 0 : Nat) = n + 1) : False := by cases h
example (n : Nat) : (0 + 0 : Nat) ≠ n + 1 := by grind
