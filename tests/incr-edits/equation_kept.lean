-- spec 043 FR6: a definition's equation, which Lean works out once and keeps, after an edit of the body.

abbrev T : Type := Bool

theorem unrelated : 1 + 1 = 2 := rfl

theorem equation : T = T := T.eq_1.trans T.eq_1.symm
#check @T.eq_1
-- incr-edits: next version (declined)
-- spec 043 FR6: a definition's equation, which Lean works out once and keeps, after an edit of the body.

abbrev T : Type := Nat

theorem unrelated : 1 + 1 = 2 := rfl

theorem equation : T = T := T.eq_1.trans T.eq_1.symm
#check @T.eq_1
