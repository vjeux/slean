-- spec 043 FR12: a tactic's uses go out as soon as it's done, while the ones behind it still work, and once more with their
-- whole command. Whoever asks for all uses as soon as the file is processed is told each of them once.
def known (n : Nat) : Nat := n

theorem below (n : Nat) : known n = n := by
  have first : known n = n := by rw [known]
  sleep 300
  have second : known n = n := first
  sleep 300
  exact second
-- lsp-edits: next version
-- spec 043 FR12: a tactic's uses go out as soon as it's done, while the ones behind it still work, and once more with their
-- whole command. Whoever asks for all uses as soon as the file is processed is told each of them once.
def known (n : Nat) : Nat := n

theorem below (n : Nat) : known n = n := by
  have first : known n = n := by rw [known]
  sleep 300
  have second : known n = n := by exact first
  sleep 300
  exact second
