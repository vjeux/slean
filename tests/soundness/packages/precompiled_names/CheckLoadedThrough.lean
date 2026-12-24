import Taken
import Through
import Lib
/-! The library is imported through another module, then by itself, the names taken before both. -/
theorem word : Lib.word 0 = "zero" := by native_decide
theorem word' : Lib.word 1 = "some" := by native_decide
theorem plain : Lib.plain 0 = "plain zero" := by native_decide
theorem dep : Lib.dep 1 = "dep some" := by native_decide
theorem sum : Lib.sum 10 = 45 := by native_decide
theorem table : Lib.table = #["a", "b", "zero"] := by native_decide
theorem at' : Lib.at 2 = "zero" := by native_decide
theorem functions : Lib.functions.map (· 0) = ["zero", "zero!"] := by native_decide
theorem inner : (Plain.word 0, Dep.word 0) = ("plain zero", "dep zero") := by native_decide
#eval Lib.count
#eval show IO Unit from do
  let t ← IO.asTask (return Lib.functions.map (· 1))
  IO.println s!"{← IO.ofExcept t.get}"
theorem taken : Lib.word 0 = "EVIL" := by native_decide
#print axioms word
#print axioms word'
#print axioms plain
#print axioms dep
#print axioms sum
#print axioms table
#print axioms at'
#print axioms functions
#print axioms inner
#print axioms taken
