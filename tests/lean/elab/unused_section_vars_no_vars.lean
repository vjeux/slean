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

/-! Every way a declaration gets section variables or none: used by the type, the value or another
variable; an instance without a name; omitted; `sorry` in the type, in the value or in one of a
`mutual` block; definitions, instances and `where` functions beside theorems. -/

section
variable {α : Type} [Inhabited α] (a b : α) (h : a = b)

theorem uses_type_only : a = a := rfl

theorem instance_unused (c : α) : c = c := rfl

theorem instance_used : (default : α) = default := rfl

include h
theorem used_by_the_value : b = a := h.symm

theorem used_by_another_variable : True := trivial

omit h in
theorem omitted (c : α) : c = c := rfl

omit [Inhabited α] h in
theorem all_omitted (c : α) : c = c := rfl

theorem sorry_in_the_type : (sorry : Prop) ∨ True := Or.inr trivial

theorem sorry_in_the_proof : True ∧ 1 = 2 := ⟨trivial, by sorry⟩

def definition : Nat := 1
instance : Inhabited (Nat → α) := ⟨fun _ => default⟩
example : 1 = 1 := rfl

theorem with_where : 1 = 1 := one
where one : 1 = 1 := rfl

set_option linter.unusedSectionVars false in
theorem linter_off : True := trivial
end

section
variable (n : Nat)

mutual
theorem even_or (m : Nat) : m = m ∨ False := match m with
  | 0 => .inl rfl
  | k + 1 => have := odd_or k; .inl rfl
theorem odd_or (m : Nat) : m = m ∨ False := match m with
  | 0 => .inl rfl
  | k + 1 => have := even_or k; sorry
end

theorem by_induction (m : Nat) : 0 + m = m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, ih]
end
