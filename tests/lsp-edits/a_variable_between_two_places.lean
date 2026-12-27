-- spec 043 FR12: one edit changes two commands, and a `variable` between them. It stays where it is, on another line at the same byte, or moves.
-- All uses of it, asked as soon as the server says that the file is processed, are at its place. (The last command still runs then.)
set_option linter.all false
theorem first : True :=
  trivial
variable (x : Nat)
theorem second : True := by
  trivial
theorem below : x + 1 = x + 1 := by rfl
theorem last : x = x := rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: one edit changes two commands, and a `variable` between them. It stays where it is, on another line at the same byte, or moves.
-- All uses of it, asked as soon as the server says that the file is processed, are at its place. (The last command still runs then.)
set_option linter.all false
theorem first : True :=   trivial
variable (x : Nat)
theorem second : True := by trivial
theorem below : x + 1 = x + 1 := by rfl
theorem last : x = x := rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: one edit changes two commands, and a `variable` between them. It stays where it is, on another line at the same byte, or moves.
-- All uses of it, asked as soon as the server says that the file is processed, are at its place. (The last command still runs then.)
set_option linter.all false
theorem first : True :=   trivial
variable (x : Nat)
theorem second : True := by decide
theorem below : x + 1 = x + 1 := by rfl
theorem last : x = x := rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: one edit changes two commands, and a `variable` between them. It stays where it is, on another line at the same byte, or moves.
-- All uses of it, asked as soon as the server says that the file is processed, are at its place. (The last command still runs then.)
set_option linter.all false
theorem first : True := trivial
variable (x : Nat)
theorem second : True := by
  decide
theorem below : x + 1 = x + 1 := by rfl
theorem last : x = x := rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: one edit changes two commands, and a `variable` between them. It stays where it is, on another line at the same byte, or moves.
-- All uses of it, asked as soon as the server says that the file is processed, are at its place. (The last command still runs then.)
set_option linter.all false
theorem first : True := by trivial
variable (x : Nat)
theorem second : True := by
  trivial
theorem below : x + 1 = x + 1 := by rfl
theorem last : x = x := rfl
#eval IO.sleep 700
