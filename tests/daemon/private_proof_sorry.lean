-- spec 030 FR18: a private or protected theorem's proof made `sorry` writes the same keys of
-- `privateConstKindsExt` and `protectedExt` again: the later commands, which read neither
-- theorem, are not elaborated again. (Proofs by `decide`: a proof by `rfl` is a definitional
-- equation, `defeqAttr`, which a later message's printing may read.)
private theorem p : 1 + 1 = 2 := by decide

protected theorem Nat.q : 2 + 2 = 4 := by decide

theorem r : 3 = 3 := rfl

#check r
-- daemon-check: next version, answered fast
-- spec 030 FR18: a private or protected theorem's proof made `sorry` writes the same keys of
-- `privateConstKindsExt` and `protectedExt` again: the later commands, which read neither
-- theorem, are not elaborated again. (Proofs by `decide`: a proof by `rfl` is a definitional
-- equation, `defeqAttr`, which a later message's printing may read.)
private theorem p : 1 + 1 = 2 := sorry

protected theorem Nat.q : 2 + 2 = 4 := by decide

theorem r : 3 = 3 := rfl

#check r
-- daemon-check: next version, answered fast
-- spec 030 FR18: a private or protected theorem's proof made `sorry` writes the same keys of
-- `privateConstKindsExt` and `protectedExt` again: the later commands, which read neither
-- theorem, are not elaborated again. (Proofs by `decide`: a proof by `rfl` is a definitional
-- equation, `defeqAttr`, which a later message's printing may read.)
private theorem p : 1 + 1 = 2 := sorry

protected theorem Nat.q : 2 + 2 = 4 := sorry

theorem r : 3 = 3 := rfl

#check r
