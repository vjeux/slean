-- spec 030 FR18: deleting the line that closes a comment makes it run to the end of the file;
-- the text up to the next command ends inside it, so the fast path must not answer.
theorem a : 1 = 1 := rfl

/- a comment
-/

theorem b : 2 = 2 := rfl

#check b
-- daemon-check: next version
-- spec 030 FR18: deleting the line that closes a comment makes it run to the end of the file;
-- the text up to the next command ends inside it, so the fast path must not answer.
theorem a : 1 = 1 := rfl

/- a comment

theorem b : 2 = 2 := rfl

#check b
-- daemon-check: next version
-- spec 030 FR18: deleting the line that closes a comment makes it run to the end of the file;
-- the text up to the next command ends inside it, so the fast path must not answer.
theorem a : 1 = 1 := rfl

/- a comment
-/

theorem b : 2 = 2 := rfl

#check b
