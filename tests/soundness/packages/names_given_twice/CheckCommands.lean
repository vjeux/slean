import Lean
/-! Two `run_cmd`s and two `#eval`s, each the last value of its own constant. -/
run_cmd
  let n := (List.range 300000).foldl (fun _ i => (#[1, 2, 3])[i % 3]!) 0
  unless n = 3 do throwError "{n}"
run_cmd
  let n := (List.range 300000).foldl (fun _ i => (#[4, 5, 6])[i % 3]!) 0
  unless n = 6 do throwError "{n}"
#eval show IO Unit from do
  let n := (List.range 300000).foldl (fun _ i => (#[1, 2, 3])[i % 3]!) 0
  unless n = 3 do throw (.userError s!"{n}")
#eval show IO Unit from do
  let n := (List.range 300000).foldl (fun _ i => (#[4, 5, 6])[i % 3]!) 0
  unless n = 6 do throw (.userError s!"{n}")
