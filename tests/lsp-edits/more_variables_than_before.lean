-- spec 043 FR12: an edited theorem takes more variables than before, or fewer: it's given numbers for them that variables of the commands
-- below had, and those have others now. All uses of each, asked as soon as the server says that the file is processed, are its own: the
-- last command still runs then.
set_option linter.all false
theorem edited : True := trivial
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: an edited theorem takes more variables than before, or fewer: it's given numbers for them that variables of the commands
-- below had, and those have others now. All uses of each, asked as soon as the server says that the file is processed, are its own: the
-- last command still runs then.
set_option linter.all false
theorem edited (v0 v1 v2 v3 v4 : Nat) : True := trivial
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: an edited theorem takes more variables than before, or fewer: it's given numbers for them that variables of the commands
-- below had, and those have others now. All uses of each, asked as soon as the server says that the file is processed, are its own: the
-- last command still runs then.
set_option linter.all false
theorem edited : True := trivial
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: an edited theorem takes more variables than before, or fewer: it's given numbers for them that variables of the commands
-- below had, and those have others now. All uses of each, asked as soon as the server says that the file is processed, are its own: the
-- last command still runs then.
set_option linter.all false

theorem edited (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) : True := trivial
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: an edited theorem takes more variables than before, or fewer: it's given numbers for them that variables of the commands
-- below had, and those have others now. All uses of each, asked as soon as the server says that the file is processed, are its own: the
-- last command still runs then.
set_option linter.all false
theorem edited (v0 v1 : Nat) : True := by
  have w := v0
  trivial
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
#eval IO.sleep 700
