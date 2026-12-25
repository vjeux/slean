import Lean
/-! spec 002 FR36: a file that goes on and ends in a command state without scopes. Lean elaborates the commands after it, asks each linter
for its options there, and says of the file's last state "invalid index", not "empty list", since it reads that one with `scopes[0]!`.
(Three of the linters: with all of them the reports are longer than the buffer of standard output, and those of standard error land
between them wherever it's written out.) -/
open Lean Elab Command
run_cmd lintersRef.modify (·.extract 0 3)
elab "#leave_all_scopes" : command => modify ({ · with scopes := [] })
#leave_all_scopes
example : 1 = 2 := by decide
