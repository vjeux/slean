-- spec 043 FR3: `simp` has `f.congr_simp` worked out, since `f` has a proof among its arguments. That's kept with `f`, so both runs of the edited
-- proof have the same, and the definition below, which asks for it as well, has it in more places than the proof left it in.
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def below (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem beside (a : Nat) : f (0 + a) (Nat.zero_le _) = f a (Nat.zero_le _) := by simp
theorem last (a : Nat) : (below a).1 = f a (Nat.zero_le _) := (below a).2
#check @f.congr_simp
#print axioms last
-- lsp-edits: next version, spliced
-- spec 043 FR3: `simp` has `f.congr_simp` worked out, since `f` has a proof among its arguments. That's kept with `f`, so both runs of the edited
-- proof have the same, and the definition below, which asks for it as well, has it in more places than the proof left it in.
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  have _e : True := trivial
  simp [h]
def below (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem beside (a : Nat) : f (0 + a) (Nat.zero_le _) = f a (Nat.zero_le _) := by simp
theorem last (a : Nat) : (below a).1 = f a (Nat.zero_le _) := (below a).2
#check @f.congr_simp
#print axioms last
-- lsp-edits: next version, spliced
-- spec 043 FR3: `simp` has `f.congr_simp` worked out, since `f` has a proof among its arguments. That's kept with `f`, so both runs of the edited
-- proof have the same, and the definition below, which asks for it as well, has it in more places than the proof left it in.
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h.symm]
def below (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem beside (a : Nat) : f (0 + a) (Nat.zero_le _) = f a (Nat.zero_le _) := by simp
theorem last (a : Nat) : (below a).1 = f a (Nat.zero_le _) := (below a).2
#check @f.congr_simp
#print axioms last
-- lsp-edits: next version, spliced
-- spec 043 FR3: `simp` has `f.congr_simp` worked out, since `f` has a proof among its arguments. That's kept with `f`, so both runs of the edited
-- proof have the same, and the definition below, which asks for it as well, has it in more places than the proof left it in.
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp only [h, Nat.add_zero]
def below (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem beside (a : Nat) : f (0 + a) (Nat.zero_le _) = f a (Nat.zero_le _) := by simp
theorem last (a : Nat) : (below a).1 = f a (Nat.zero_le _) := (below a).2
#check @f.congr_simp
#print axioms last
-- lsp-edits: next version, spliced
-- spec 043 FR3: `simp` has `f.congr_simp` worked out, since `f` has a proof among its arguments. That's kept with `f`, so both runs of the edited
-- proof have the same, and the definition below, which asks for it as well, has it in more places than the proof left it in.
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  subst h; simp
def below (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem beside (a : Nat) : f (0 + a) (Nat.zero_le _) = f a (Nat.zero_le _) := by simp
theorem last (a : Nat) : (below a).1 = f a (Nat.zero_le _) := (below a).2
#check @f.congr_simp
#print axioms last
