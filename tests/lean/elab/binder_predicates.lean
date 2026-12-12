/-!
The `binder_predicate` command (Lean/Elab/BinderPredicates.lean): `elabBinderPred`'s `syntax … : binderPred`
declaration and `satisfies_binder_pred%` macro rules (doc comments, names, priorities, `local`,
attributes), the binder predicates in use, and `checkBinderPredicate`'s missing-docs lint
(spec 001 FR1/FR3).
-/

/-- doc for my pred -/
binder_predicate x " ≪ " y:term => `($x < $y)
binder_predicate (name := myPred2) (priority := high) x " ⋘ " y:term:max z:term:max => `($x + $y < $z)
local binder_predicate x " ⋙ " y:term => `($x > $y)
/-- error: Invalid `[inherit_doc]` attribute: Could not infer doc source -/
#guard_msgs in
@[inherit_doc] binder_predicate x " ⊲ " y:term => `($x ≤ $y)

example : ∃ x ≪ 3, x = 1 := ⟨1, by decide, rfl⟩
example : ∀ x ⋘ 1 5, x + 1 < 5 := by intro x h; omega
example : ∃ x ⋙ 3, x = 4 := ⟨4, by decide, rfl⟩
#check ∃ x ⊲ 3, x = 1
#check ∀ y ⋙ 2, y ≠ 0

/--
warning: missing doc string for binder predicate

Note: This linter can be disabled with `set_option linter.missingDocs false`
-/
#guard_msgs in
set_option linter.missingDocs true in
binder_predicate x " ⊳ " y:term => `($x ≥ $y)

/--
warning: missing doc string for binder predicate namedPredNoDoc

Note: This linter can be disabled with `set_option linter.missingDocs false`
-/
#guard_msgs in
set_option linter.missingDocs true in
binder_predicate (name := namedPredNoDoc) x " ⊴ " y:term => `($x ≥ $y)
