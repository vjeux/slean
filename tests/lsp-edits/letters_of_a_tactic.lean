-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  s
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 5
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  si
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 5
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  sim
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 6
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h] <;>
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 6
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp only [f
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 5
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp only [f]; ex
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp only [f]; exact h
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  exact (
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  exact (by simp [h])
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  first | s
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 5
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  first | skip | simp [h
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b :=
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b)
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theor
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 5
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37: a tactic that's typed letter by letter, a bracket that's still open, and a theorem that has no proof yet. Behind each of these the parser goes on somewhere else than
-- before, and the commands below are found again one command further down.
def f (n : Nat) : Nat := n
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
theorem behind (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
/-- A comment, whose first letters some edits could take for theirs. -/
theorem commented (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
example (a : Nat) : f (f a) = a := by simp
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
