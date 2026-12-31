import Lean
#eval IO.println "before"
#eval (IO.Process.exit 3 : IO Unit)
theorem after : 1 = 1 := rfl
