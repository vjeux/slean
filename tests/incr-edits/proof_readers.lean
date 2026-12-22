-- spec 043 FR1, FR5: a proof is edited, and later commands read it: `#print axioms` (directly, and
-- through a theorem above it) and an evaluation, which refuses a term that depends on `sorry`. The
-- commands before the first of them are given back; that one and those after it are elaborated
-- again.
axiom cheat (p : Prop) : p

theorem small : 2 < 5 := by
  decide

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem above : 2 < 5 ∧ 2 < 5 := by
  exact ⟨small, small⟩

#print axioms above
#print axioms before

def five : Fin 5 := ⟨2, small⟩

#eval five

theorem last (n : Nat) : 0 + n = n := by
  simp

#print axioms last
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR5: a proof is edited, and later commands read it: `#print axioms` (directly, and
-- through a theorem above it) and an evaluation, which refuses a term that depends on `sorry`. The
-- commands before the first of them are given back; that one and those after it are elaborated
-- again.
axiom cheat (p : Prop) : p

theorem small : 2 < 5 := by
  exact cheat _

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem above : 2 < 5 ∧ 2 < 5 := by
  exact ⟨small, small⟩

#print axioms above
#print axioms before

def five : Fin 5 := ⟨2, small⟩

#eval five

theorem last (n : Nat) : 0 + n = n := by
  simp

#print axioms last
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR5: a proof is edited, and later commands read it: `#print axioms` (directly, and
-- through a theorem above it) and an evaluation, which refuses a term that depends on `sorry`. The
-- commands before the first of them are given back; that one and those after it are elaborated
-- again.
axiom cheat (p : Prop) : p

theorem small : 2 < 5 := by
  sorry

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem above : 2 < 5 ∧ 2 < 5 := by
  exact ⟨small, small⟩

#print axioms above
#print axioms before

def five : Fin 5 := ⟨2, small⟩

#eval five

theorem last (n : Nat) : 0 + n = n := by
  simp

#print axioms last
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR5: a proof is edited, and later commands read it: `#print axioms` (directly, and
-- through a theorem above it) and an evaluation, which refuses a term that depends on `sorry`. The
-- commands before the first of them are given back; that one and those after it are elaborated
-- again.
axiom cheat (p : Prop) : p

theorem small : 2 < 5 := by
  exact
    Nat.lt_of_lt_of_le (by decide) (Nat.le_refl 5)

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem above : 2 < 5 ∧ 2 < 5 := by
  exact ⟨small, small⟩

#print axioms above
#print axioms before

def five : Fin 5 := ⟨2, small⟩

#eval five

theorem last (n : Nat) : 0 + n = n := by
  simp

#print axioms last
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR5: a proof is edited, and later commands read it: `#print axioms` (directly, and
-- through a theorem above it) and an evaluation, which refuses a term that depends on `sorry`. The
-- commands before the first of them are given back; that one and those after it are elaborated
-- again.
axiom cheat (p : Prop) : p

theorem small : 2 < 5 := by
  decide

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem above : 2 < 5 ∧ 2 < 5 := by
  exact ⟨small, small⟩

#print axioms above
#print axioms before

def five : Fin 5 := ⟨2, small⟩

#eval five

theorem last (n : Nat) : 0 + n = n := by
  simp

#print axioms last
