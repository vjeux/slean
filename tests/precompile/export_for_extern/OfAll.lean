import Plain
import Across
import Answers
import Apart
import Same
import ByMacro
/-! `Plain` and `Answers` stay in memory: no C code that one of them imports may call them. -/
theorem numbers : (Across.nine 2, Apart.twice 1, Plain.double 4, Answers.impl 1) = (18, 81, 8, 701) := by native_decide
theorem byMacro : ByMacro.add 2 = 11 := by native_decide
theorem text : Same.hello = "the library's own" := by native_decide
