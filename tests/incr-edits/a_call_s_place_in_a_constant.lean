-- spec 043 FR30: the equation of a function by well-founded recursion has the place of the recursive call in it, which Lean's
-- elaborator notes in the term: below an edit it's where the call stands now, in what's written too.
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem between : 1 + 1 = 2 := rfl

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n

theorem ofNone : halves 0 = 0 := by unfold halves; simp
-- incr-edits: next version (spliced)
-- spec 043 FR30: the equation of a function by well-founded recursion has the place of the recursive call in it, which Lean's
-- elaborator notes in the term: below an edit it's where the call stands now, in what's written too.
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp (id hq)

theorem between : 1 + 1 = 2 := rfl

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n

theorem ofNone : halves 0 = 0 := by unfold halves; simp
