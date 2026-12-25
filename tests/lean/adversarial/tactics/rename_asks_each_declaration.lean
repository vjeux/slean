/-!
`rename t => h` takes the last hypothesis whose type is `t`. It compares the type with that of each declaration of the local context, from the last one, and
only then asks whether the user may see it. So a hole in `t` can be filled by one that isn't shown, as the declaration that `let rec` leaves for its
function, and then no hypothesis fits any more.
-/
theorem a_hole (a : Nat) (h : a = 1) : a = 1 := by
  let rec foo : Nat → Nat := fun x => x
  rename _ => k
  exact k
theorem an_arrow_of_holes (a : Nat) (h : a = 1) : a = 1 := by
  let rec foo : a = a → Nat := fun _ => 0
  rename _ → _ => k
  exact h
theorem an_equation_of_holes (a : Nat) (h : a = 1) : a = 1 := by
  let rec foo : Nat → Nat := fun x => x
  rename _ = _ => k
  exact k
theorem two_functions (a : Nat) (f : Nat → Nat) (h : f a = 1) : f a = 1 := by
  let rec foo : Nat → Nat := fun x => x
  let rec bar : Nat → Bool := fun x => x == 0
  rename Nat → _ => k
  exact h
theorem without_one (a : Nat) (h : a = 1) : a = 1 := by
  rename _ => k
  exact k
theorem in_a_case (a : Nat) (h : a = 1) : a = 1 := by
  cases a with
  | zero => rename _ => k; exact k
  | succ n => rename _ => k; exact k
-- in a definition that calls itself, and in a `do` block with variables that change
theorem itself : (n : Nat) → n = n
  | 0 => rfl
  | n + 1 => by have h := itself n; rename _ = _ => k; exact congrArg (· + 1) k
theorem itself' : (n : Nat) → n = n
  | 0 => rfl
  | n + 1 => by have h := itself' n; rename _ => k; exact congrArg (· + 1) k
example : IO Unit := do
  let mut x := 0
  if x = 0 then x := 1
  have : x = x := by rename _ => k; rfl
  pure ()
