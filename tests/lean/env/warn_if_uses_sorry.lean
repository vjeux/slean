/-!
`warnIfUsesSorry`'s warning in Rust (spec 017 FR14): the `sorry` it names is found by
`Declaration.forEachSorryM` in `MetaM` (binders entered with fresh free variables, a synthetic
`sorry` preferred), and no warning once an error is logged.
-/

theorem plain : True := sorry

theorem underBinders (n : Nat) (h : n = n) : ∀ m : Nat, m + n = n + m := fun m => sorry

def inBody (x : Nat) : Nat :=
  let y := x + 1
  y + sorry

theorem twoSorries : True ∧ True := ⟨sorry, sorry⟩

example : 1 = 1 := by sorry

theorem afterError : True := by
  exact (sorry : False).elim
  exact trivial

set_option warn.sorry false in
theorem silenced : True := sorry
