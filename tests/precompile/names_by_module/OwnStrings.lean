import Takes
import Counts

/-! `Takes`, which `Word` doesn't import, declares the names that Lean's compiler gave `word`'s strings. -/

theorem right : length 30000 = 130000 := by native_decide
example : word 1 = "defgh" := by native_decide
/-- cannot tell which function `word._closed_0` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
example : word._closed_0 = "abcdefghijklmnop" := by native_decide
example : True := by
  fail_if_success have wrong : length 30000 = 160000 := by native_decide
  trivial
