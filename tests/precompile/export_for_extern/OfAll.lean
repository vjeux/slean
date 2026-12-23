import Plain
import Asks
import Across
import Answers
import Apart
import Same
/-! `Plain` stays in memory. -/
theorem numbers : (Asks.twice 1, Across.nine 2, Apart.twice 1, Plain.double 4) = (1401, 18, 81, 8) := by native_decide
theorem text : Same.hello = "the library's own" := by native_decide
