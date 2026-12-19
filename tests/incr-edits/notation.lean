-- spec 043 FR6: an edit to a notation declines (the later commands are parsed with it).

infixl:65 " +++ " => Nat.add

theorem later (a b : Nat) : a +++ b = b +++ a := Nat.add_comm a b
-- incr-edits: next version (declined)
-- spec 043 FR6: an edit to a notation declines (the later commands are parsed with it).

infixl:66 " +++ " => Nat.add

theorem later (a b : Nat) : a +++ b = b +++ a := Nat.add_comm a b
