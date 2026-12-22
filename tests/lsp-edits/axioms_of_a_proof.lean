-- spec 043 FR5: `#print axioms` reads every proof it walks. After an edit of a proof, the commands
-- before the first that reads it come from the version before, and that one, and those after it,
-- are elaborated again.
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

def between : Nat := 1

#print axioms t

theorem after (n : Nat) : n + 0 = n := by simp

#print axioms after
-- lsp-edits: next version, spliced
-- spec 043 FR5: `#print axioms` reads every proof it walks. After an edit of a proof, the commands
-- before the first that reads it come from the version before, and that one, and those after it,
-- are elaborated again.
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

def between : Nat := 1

#print axioms t

theorem after (n : Nat) : n + 0 = n := by simp

#print axioms after
-- lsp-edits: next version, spliced
-- spec 043 FR5: `#print axioms` reads every proof it walks. After an edit of a proof, the commands
-- before the first that reads it come from the version before, and that one, and those after it,
-- are elaborated again.
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by sorry

def between : Nat := 1

#print axioms t

theorem after (n : Nat) : n + 0 = n := by simp

#print axioms after
-- lsp-edits: next version
-- spec 043 FR5: `#print axioms` reads every proof it walks. After an edit of a proof, the commands
-- before the first that reads it come from the version before, and that one, and those after it,
-- are elaborated again.
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

def between : Nat := 1

#print axioms t

theorem after (n : Nat) : n + 0 = n := by simp

#print axioms after
-- lsp-edits: next version, spliced
-- spec 043 FR5: `#print axioms` reads every proof it walks. After an edit of a proof, the commands
-- before the first that reads it come from the version before, and that one, and those after it,
-- are elaborated again.
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by
  constructor
  · exact hp
  · exact cheat _

def between : Nat := 1

#print axioms t

theorem after (n : Nat) : n + 0 = n := by simp

#print axioms after
-- lsp-edits: next version
-- spec 043 FR5: `#print axioms` reads every proof it walks. After an edit of a proof, the commands
-- before the first that reads it come from the version before, and that one, and those after it,
-- are elaborated again.
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by exact ⟨hp, hp⟩

def between : Nat := 1

#print axioms t

theorem after (n : Nat) : n + 0 = n := by simp

#print axioms after
