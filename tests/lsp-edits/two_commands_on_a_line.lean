-- spec 031 FR99, spec 043 FR24: the edited command begins on a line after another one, whose names take two UTF-16
-- units a letter: what stands before it on that line stays, the rest of the file moves.
def 𝔸𝔹 (𝔵 : Nat) : Nat := 𝔵 theorem 𝔸_is : 𝔸𝔹 𝔫 = 𝔫 := by rfl

/-- 𝔸 → 𝔹 -/ theorem below (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := by rw [𝔸_is]
theorem of_both (𝔵 : Nat) : 𝔸𝔹 (𝔸𝔹 𝔵) = 𝔵 := by simp only [𝔸𝔹]
example (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := below _
-- lsp-edits: next version, answered fast, spliced
-- spec 031 FR99, spec 043 FR24: the edited command begins on a line after another one, whose names take two UTF-16
-- units a letter: what stands before it on that line stays, the rest of the file moves.
def 𝔸𝔹 (𝔵 : Nat) : Nat := 𝔵 theorem 𝔸_is : 𝔸𝔹 𝔫 = 𝔫 := by
                                  skip
                                  rfl

/-- 𝔸 → 𝔹 -/ theorem below (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := by rw [𝔸_is]
theorem of_both (𝔵 : Nat) : 𝔸𝔹 (𝔸𝔹 𝔵) = 𝔵 := by simp only [𝔸𝔹]
example (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := below _
-- lsp-edits: next version, answered fast, spliced
-- spec 031 FR99, spec 043 FR24: the edited command begins on a line after another one, whose names take two UTF-16
-- units a letter: what stands before it on that line stays, the rest of the file moves.
def 𝔸𝔹 (𝔵 : Nat) : Nat := 𝔵 theorem 𝔸_is : 𝔸𝔹 𝔫 = 𝔫 := by first | rfl | skip

/-- 𝔸 → 𝔹 -/ theorem below (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := by rw [𝔸_is]
theorem of_both (𝔵 : Nat) : 𝔸𝔹 (𝔸𝔹 𝔵) = 𝔵 := by simp only [𝔸𝔹]
example (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := below _
-- lsp-edits: next version, answered fast, spliced
-- spec 031 FR99, spec 043 FR24: the edited command begins on a line after another one, whose names take two UTF-16
-- units a letter: what stands before it on that line stays, the rest of the file moves.
def 𝔸𝔹 (𝔵 : Nat) : Nat := 𝔵 theorem 𝔸_is : 𝔸𝔹 𝔫 = 𝔫 := by

                                  rfl

/-- 𝔸 → 𝔹 -/ theorem below (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := by rw [𝔸_is]
theorem of_both (𝔵 : Nat) : 𝔸𝔹 (𝔸𝔹 𝔵) = 𝔵 := by simp only [𝔸𝔹]
example (𝔵 : Nat) : 𝔸𝔹 𝔵 = 𝔵 := below _
