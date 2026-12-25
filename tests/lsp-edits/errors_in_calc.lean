-- spec 003 FR13: a `calc` whose relation waits for a type that isn't there, as a term and as a tactic, and an edit above it. What says
-- that its steps don't fit waits with it, and an error message keeps that; the server gives messages to a task: until Dec 25, 2026
-- it belonged to one thread, and each of these ended the process (#56).
instance : @Trans Int Int Int (· < ·) (· < ·) (· < ·) where
  trans := sorry

example {n : Bad} : n ^ 2 < 1 :=
  calc
    n ^ 2 < 1 ^ 2 := sorry
    _ < 1 := sorry

example {n : Bad} : n ^ 2 < 1 := by
  calc
    n ^ 2 < 1 ^ 2 := sorry
    _ < 1 := sorry

example {n : Bad} : n ^ 2 < 1 := by
  calc n ^ 2
    _ < 1 ^ 2 := sorry
    _ < bad := sorry
    _ < 1 := bad
-- lsp-edits: next version
-- spec 003 FR13: a `calc` whose relation waits for a type that isn't there, as a term and as a tactic, and an edit above it. What says
-- that its steps don't fit waits with it, and an error message keeps that; the server gives messages to a task: until Dec 25, 2026
-- it belonged to one thread, and each of these ended the process (#56).
instance : @Trans Int Int Int (· < ·) (· < ·) (· < ·) where
  trans := sorry

theorem above : 1 = 1 := rfl

example {n : Bad} : n ^ 2 < 1 :=
  calc
    n ^ 2 < 1 ^ 2 := sorry
    _ < 1 := sorry

example {n : Bad} : n ^ 2 < 1 := by
  calc
    n ^ 2 < 1 ^ 2 := sorry
    _ < 1 := sorry

example {n : Bad} : n ^ 2 < 1 := by
  calc n ^ 2
    _ < 1 ^ 2 := sorry
    _ < 2 := sorry
    _ < 1 := bad
