-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- the axiom in place of a proof
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- the axiom in place of a proof
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- with `#print t` above
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

#print t

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- with `#print t` above
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

#print t

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- with a theorem that uses it
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

theorem user (p : Prop) (hp : p) : p ∧ p := t p hp

#print axioms user

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- with a theorem that uses it
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

theorem user (p : Prop) (hp : p) : p ∧ p := t p hp

#print axioms user

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- a tactic block to another
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by exact ⟨hp, hp⟩

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- a tactic block to another
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by exact cheat _

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- to `sorry`
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by exact ⟨hp, hp⟩

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- to `sorry`
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by sorry

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- to a proof with an error
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by exact ⟨hp, hp⟩

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- to a proof with an error
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := by exact ⟨hp, 5⟩

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- a constant applied to another
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := And.intro hp hp

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- a constant applied to another
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- away from the axiom
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- away from the axiom
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := And.intro hp hp

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- to `Classical.choice`
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := And.intro hp hp

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- to `Classical.choice`
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, Classical.byContradiction fun h => h hp⟩

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- with a definition between
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := And.intro hp hp

def x := 1

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- with a definition between
axiom cheat (p : Prop) : p

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

def x := 1

#print axioms t
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- a definition's value
axiom cheat (p : Prop) : p

def d : Nat := 5

#eval d

#print d

#print axioms d

#reduce d

example : d = 5 := rfl
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- a definition's value
axiom cheat (p : Prop) : p

def d : Nat := 6

#eval d

#print d

#print axioms d

#reduce d

example : d = 5 := rfl
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- an instance's value
axiom cheat (p : Prop) : p

instance i : Inhabited Nat := ⟨5⟩

#eval (default : Nat)

#print axioms i
-- lsp-edits: next version
-- spec 043 FR5: what the commands below an edited proof or value say of it (adversarial-tests, Dec 21).
-- an instance's value
axiom cheat (p : Prop) : p

instance i : Inhabited Nat := ⟨6⟩

#eval (default : Nat)

#print axioms i
