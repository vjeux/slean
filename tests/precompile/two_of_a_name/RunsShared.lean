import SharedBetween
import SharedUses
/-! The same of a library that is linked, without one in memory beside it. -/

/-! `SharedBetween` -/
/-- cannot tell which function `SharedMakes.r._redArg` is: the module `SharedTakes` declares one -/
#guard_msgs (error, substring := true) in
#eval SharedBetween.callsR 0
/-- cannot tell which function `SharedMakes.r._redArg` is: the module `SharedTakes` declares one -/
#guard_msgs (error, substring := true) in
#eval SharedBetween.callsItsName 0
/-- cannot tell which function `SharedMakes.b._boxed` is: the module `SharedTakes` declares one -/
#guard_msgs (error, substring := true) in
#eval SharedBetween.closesOverB 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : SharedBetween.callsR 0 = 1 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : SharedBetween.callsItsName 0 = 100 := by native_decide
def oftenSharedBetween : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => oftenSharedBetween n ((s + (SharedBetween.namesNone n).1.1) % 1000)
theorem rightSharedBetween : oftenSharedBetween 5000 0 = 500 := by native_decide

theorem right_often : SharedMakes.often 200001 0 = 65 ∧ SharedTakes.often 5001 0 = 100 := by native_decide
theorem right_alone : SharedTakes.later._redArg 0 = 100 ∧ [[5]].map SharedTakes.later._boxed = [[78, 5]] := by native_decide

/-! `SharedBoth` -/
theorem right_b : SharedBoth.b 1 = 2 ∧ SharedUses.callsB 1 = 2 ∧ SharedBoth.clear 4 = 8 := by native_decide
/-- cannot tell which function `SharedBoth.b._boxed` is: the module `SharedBoth` declares one -/
#guard_msgs (error, substring := true) in
#eval SharedUses.closesOverB 0
/-- cannot tell which function `SharedBoth.b._boxed` is: the module `SharedBoth` declares one -/
#guard_msgs (error, substring := true) in
#eval SharedUses.readsKept 0
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : SharedUses.closesOverB 1 ≠ 2 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : SharedUses.readsKept 1 ≠ 5 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : SharedBoth.app SharedBoth.b 1 ≠ 2 := by native_decide
