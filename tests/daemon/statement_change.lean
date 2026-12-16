-- spec 030 FR18: a later command naming a declaration whose statement changed reads it where
-- recordings do not see (#check formats the signature when the message is printed).
theorem foo : True ↔ True := Iff.rfl

theorem bar : 1 = 1 := rfl

#check foo
-- daemon-check: next version
-- spec 030 FR18: a later command naming a declaration whose statement changed reads it where
-- recordings do not see (#check formats the signature when the message is printed).
theorem foo : (True ↔ True) ∧ True := ⟨Iff.rfl, trivial⟩

theorem bar : 1 = 1 := rfl

#check foo
