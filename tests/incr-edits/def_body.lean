-- spec 043 FR6: an edit to a definition's body declines (a later proof unfolds it).

def f : Nat := 1

theorem f_eq : f = 1 := rfl

theorem later (n : Nat) : n + 0 = n := by
  simp
-- incr-edits: next version (declined)
-- spec 043 FR6: an edit to a definition's body declines (a later proof unfolds it).

def f : Nat := 0 + 1

theorem f_eq : f = 1 := rfl

theorem later (n : Nat) : n + 0 = n := by
  simp
