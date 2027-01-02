import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
-- lsp-edits: next version, spliced 3, answered fast
import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  skip
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
-- lsp-edits: next version, answered fast
import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem more : True := trivial
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  skip
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
-- lsp-edits: next version, answered fast
import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem more : True := trivial
theorem more_yet : True := trivial
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  skip
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
-- lsp-edits: next version, spliced 3, answered fast
import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem more : True := trivial
theorem more_yet : True := trivial
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  skip
  skip
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
-- lsp-edits: next version, answered fast
import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  skip
  skip
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
-- lsp-edits: next version, spliced 2, answered fast
import Lean
-- spec 043 FR43: a proof edited at its end goes on from the version before, whose generators of names come with what's kept. These are its own: so below a theorem that's added or taken out, which takes as many names as it likes, the edited one is given back with the others. (Until Jan 2, 2027 it counted as one that goes by other numbers, and everything below ran again.)
theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem edited (a b c : Nat) (h : a < b) (g : b < c) : a + 1 < c := by
  simp only [Nat.add_comm] at *
  skip
  skip
  omega
theorem second (a b : Nat) : a + b = b + a := by
  simpa [Nat.add_comm]
theorem third (xs : List Nat) : xs ++ [] = xs := by simp
theorem last : True := trivial
