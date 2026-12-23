/-!
spec 023 FR114: a binder's and a `let`'s type get Lean's error contexts
(`registerFailedToInferBinderTypeInfo`, `elabLetDeclAux`'s `registerLevelMVarErrorExprInfo`), so a
universe level left unassigned is reported at the binder, as stock reports it.
-/

example : Nat := (fun (_ : Sort _) => 1) PUnit
example : Nat := (fun (α : Sort _) (x : Nat) => x) PUnit 1
example : Nat := let x : Sort _ := PUnit; 1
example : Nat := have x : Sort _ := PUnit; 1
example : Nat := (fun (_ : (α : Sort _) → α → α) => 1) (fun _ a => a)
theorem t : (∀ (α : Sort _), α → α) → True := fun _ => trivial
