import Both
import KeptBoth
import Between
import KeptBetween
/-! The code of modules that see two functions of one name, run by a file: it says so where it comes to that name. -/

/-! `Both` -/
/-- cannot tell which function `Both.r._redArg` is: the module `Both` declares one -/
#guard_msgs (error, substring := true) in
#eval Both.callsR 0
/-- cannot tell which function `Both.r._redArg` is: the module `Both` declares one -/
#guard_msgs (error, substring := true) in
#eval Both.callsItsName 0
/-- cannot tell which function `Both.b._boxed` is: the module `Both` declares one -/
#guard_msgs (error, substring := true) in
#eval Both.closesOverB 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Both.callsR 0 = 1 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Both.callsItsName 0 = 100 := by native_decide
def oftenBoth : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => oftenBoth n ((s + Both.clear n) % 1000)
theorem rightBoth : oftenBoth 5000 0 = 0 := by native_decide
theorem rightBothG : Both.often 5000 = 12587500 := by native_decide

/-! `KeptBoth` -/
/-- cannot tell which function `KeptBoth.r._redArg` is: the module `KeptBoth` declares one -/
#guard_msgs (error, substring := true) in
#eval KeptBoth.callsR 0
/-- cannot tell which function `KeptBoth.r._redArg` is: the module `KeptBoth` declares one -/
#guard_msgs (error, substring := true) in
#eval KeptBoth.callsItsName 0
/-- cannot tell which function `KeptBoth.b._boxed` is: the module `KeptBoth` declares one -/
#guard_msgs (error, substring := true) in
#eval KeptBoth.closesOverB 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : KeptBoth.callsR 0 = 1 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : KeptBoth.callsItsName 0 = 100 := by native_decide
def oftenKeptBoth : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => oftenKeptBoth n ((s + KeptBoth.clear n) % 1000)
theorem rightKeptBoth : oftenKeptBoth 5000 0 = 0 := by native_decide
theorem rightKeptBothG : KeptBoth.often 5000 = 12587500 := by native_decide

/-! `Between` -/
/-- cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
#eval Between.callsR 0
/-- cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
#eval Between.callsItsName 0
/-- cannot tell which function `Makes.b._boxed` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
#eval Between.closesOverB 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Between.callsR 0 = 1 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Between.callsItsName 0 = 100 := by native_decide
def oftenBetween : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => oftenBetween n ((s + (Between.namesNone n).1.1) % 1000)
theorem rightBetween : oftenBetween 5000 0 = 500 := by native_decide

/-! `KeptBetween` -/
/-- cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
#eval KeptBetween.callsR 0
/-- cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
#eval KeptBetween.callsItsName 0
/-- cannot tell which function `Makes.b._boxed` is: the module `Takes` declares one -/
#guard_msgs (error, substring := true) in
#eval KeptBetween.closesOverB 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : KeptBetween.callsR 0 = 1 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : KeptBetween.callsItsName 0 = 100 := by native_decide
def oftenKeptBetween : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => oftenKeptBetween n ((s + (KeptBetween.namesNone n).1.1) % 1000)
theorem rightKeptBetween : oftenKeptBetween 5000 0 = 500 := by native_decide

theorem right_often : Makes.often 200001 0 = 65 ∧ Takes.often 5001 0 = 100 := by native_decide
theorem right_alone : Takes.later._redArg 0 = 100 ∧ [[5]].map Takes.later._boxed = [[78, 5]] := by native_decide
