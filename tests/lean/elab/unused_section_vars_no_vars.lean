/-! spec 023 FR10: the `linter.unusedSectionVars` check skips its `hasSorry` walks when a
declaration has no section variables, with the same messages: a theorem that includes an unused
section variable is linted, one whose proof uses `sorry` is not, and declarations with no section
variables (definitions, examples, theorems in a section without `variable`s) are never linted. -/

section
variable (n : Nat) (h : n = n)

include h in
theorem uses_nothing : 1 = 1 := rfl

include h in
theorem uses_nothing_sorry : 2 = 2 := sorry

theorem uses_n : n = n := rfl

def d : Nat := 3

example : d = 3 := rfl
end

section
theorem no_vars : 3 = 3 := rfl

theorem no_vars_sorry : 4 = 4 := sorry

example : 5 = 5 := by decide
end
