-- spec 043 FR6: the declaration doesn't parse behind its proof. Lean says so, elaborates what the theorem states and never its
-- proof, and the commands below go by that statement. As a whole it has one constant for all such theorems, which says nothing.
theorem c5 : 0 + 6 = 6 + 0 := by simp
where c5

#check c5

example : 0 + 6 = 6 + 0 := by exact c5
-- lsp-edits: next version
-- spec 043 FR6: the declaration doesn't parse behind its proof. Lean says so, elaborates what the theorem states and never its
-- proof, and the commands below go by that statement. As a whole it has one constant for all such theorems, which says nothing.
theorem c5 : 0 + 8 = 8 + 0 := by simp
where c5

#check c5

example : 0 + 6 = 6 + 0 := by exact c5
