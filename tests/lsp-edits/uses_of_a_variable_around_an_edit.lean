-- spec 043 FR12: uses of a `variable` in the edited command and in those above and below it are uses of one variable, as soon as the server
-- says that the file is processed. (The last command still runs then.)
set_option linter.all false
variable (x y : Nat)
theorem above : x + y = x + y := rfl
theorem edited : x = x := rfl
theorem below : x + y = x + y := by rfl
section
variable (z : Nat)
theorem inner : x + z = x + z := rfl
end
theorem last : y = y := by
  have h : x = x := rfl
  rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: uses of a `variable` in the edited command and in those above and below it are uses of one variable, as soon as the server
-- says that the file is processed. (The last command still runs then.)
set_option linter.all false
variable (x y : Nat)
theorem above : x + y = x + y := rfl
theorem edited : x + y = x + y := by rfl
theorem below : x + y = x + y := by rfl
section
variable (z : Nat)
theorem inner : x + z = x + z := rfl
end
theorem last : y = y := by
  have h : x = x := rfl
  rfl
#eval IO.sleep 700
-- lsp-edits: next version
-- spec 043 FR12: uses of a `variable` in the edited command and in those above and below it are uses of one variable, as soon as the server
-- says that the file is processed. (The last command still runs then.)
set_option linter.all false
variable (x y : Nat)
theorem above : x + y = x + y := rfl
theorem edited (n : Nat) : x + n = x + n := by
  have m := x
  rfl
theorem below : x + y = x + y := by rfl
section
variable (z : Nat)
theorem inner : x + z = x + z := rfl
end
theorem last : y = y := by
  have h : x = x := rfl
  rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: uses of a `variable` in the edited command and in those above and below it are uses of one variable, as soon as the server
-- says that the file is processed. (The last command still runs then.)
set_option linter.all false
variable (x y : Nat)
theorem above : x + y = x + y := rfl
theorem edited : y = y := rfl
theorem below : x + y = x + y := by rfl
section
variable (z : Nat)
theorem inner : x + z = x + z := rfl
end
theorem last : y = y := by
  have h : x = x := rfl
  rfl
#eval IO.sleep 700
-- lsp-edits: next version, answered fast
-- spec 043 FR12: uses of a `variable` in the edited command and in those above and below it are uses of one variable, as soon as the server
-- says that the file is processed. (The last command still runs then.)
set_option linter.all false
variable (x y : Nat)
theorem above : x + y = x + y := rfl
theorem edited : True := trivial
theorem below : x + y = x + y := by rfl
section
variable (z : Nat)
theorem inner : x + z = x + z := rfl
end
theorem last : y = y := by
  have h : x = x := rfl
  rfl
#eval IO.sleep 700
-- lsp-edits: next version
-- spec 043 FR12: uses of a `variable` in the edited command and in those above and below it are uses of one variable, as soon as the server
-- says that the file is processed. (The last command still runs then.)
set_option linter.all false
variable (x y : Nat)
theorem above : x + y = x + y := rfl
theorem edited : x = x := by
  rfl
theorem below : x + y = x + y := by rfl
section
variable (z : Nat)
theorem inner : x + z = x + z := rfl
end
theorem last : y = y := by
  have h : x = x := rfl
  rfl
#eval IO.sleep 700
