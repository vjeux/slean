-- strict-refuses: the `example` rests on what compiled code said (`native_decide`)
-- As in `an_example_on_the_files_own_axiom.lean`: that it needs an axiom beside Lean's three is said nowhere.
example : (List.range 100).foldl (· + ·) 0 = 4950 := by native_decide
