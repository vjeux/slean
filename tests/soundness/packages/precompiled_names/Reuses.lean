import Taken
import RunsLib
import Lib
/-! The machine code `RunsLib` made is used again when one process builds both files. The library's
reference is one, whoever reads it. -/
theorem often' : Lib.often 100000 = 350000 := by native_decide
theorem tag : Lib.tag 0 = "even" := by native_decide
theorem phrase : Std.Http.Status.reasonPhrase 0 = "zero" := by native_decide
#eval show IO Unit from do
  Lib.start.set 100
  unless (← Lib.count) = 101 do throw (.userError "two references")
