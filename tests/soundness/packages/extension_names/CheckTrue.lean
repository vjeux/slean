import Taken
theorem right : value 0 = 2 := by native_decide
#print axioms right
#eval show IO Unit from do
  unless (List.range 100000).foldl (fun a i => a + value i) 0 == 5000150000 do
    throw (.userError "another function's code")
