import Lean
open Lean Elab Command
run_cmd enableInfoTree false
example : True := trivial
theorem x : 1 = 1 := by simp
#info_trees in
example : True := trivial
run_cmd enableInfoTree true
example : True := trivial
