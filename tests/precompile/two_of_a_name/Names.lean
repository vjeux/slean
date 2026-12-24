import Lean
import Makes
import Takes
import Both
/-! Code of a file that names one of two functions which it imports. -/

/-- error: cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one, and Lean's compiler made another one of that name in the module `Makes`, for `Makes.r`. Rename the one that `Takes` declares. -/
#guard_msgs in
def callsR (n : Nat) : Nat := Makes.r n 1
/-- error: cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one, and Lean's compiler made another one of that name in the module `Makes`, for `Makes.r`. Rename the one that `Takes` declares. -/
#guard_msgs in
def callsItsName (n : Nat) : Nat := Makes.r._redArg n
/-- error: cannot tell which function `Makes.b._boxed` is: the module `Takes` declares one, and Lean's compiler made another one of that name in the module `Makes`, for `Makes.b`. Rename the one that `Takes` declares. -/
#guard_msgs in
def closesOverB (n : UInt8) : UInt8 := Makes.app Makes.b n
/-- error: cannot tell which function `Makes.fs._lam_0` is: the module `Takes` declares one, and Lean's compiler made another one of that name in the module `Makes`, for `Makes.fs`. Rename the one that `Takes` declares. -/
#guard_msgs in
def callsLam (n : Nat) : Nat := Makes.fs._lam_0 n
/-- error: cannot tell which function `Both.r._redArg` is: the module `Both` declares one, and Lean's compiler made another one of that name there, for `Both.r`. Rename the one that `Both` declares. -/
#guard_msgs in
def callsBoth (n : Nat) : Nat := Both.r n 1
/-- error: cannot tell which function `Both.b._boxed` is: the module `Both` declares one, and Lean's compiler made another one of that name there, for `Both.b`. Rename the one that `Both` declares. -/
#guard_msgs in
def closesOverBoth (n : UInt8) : UInt8 := Both.app Both.b n

/-! Nothing is proved of them. -/
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Makes.r 0 0 = 1 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
example : Makes.r 0 0 = 100 := by native_decide

/-! What is asked for by its name. -/
open Lean in
unsafe def askUnsafe (f : Name) : CoreM Nat := do return (← evalConst (Nat → Nat) f) 0
@[implemented_by askUnsafe] opaque ask (f : Lean.Name) : Lean.CoreM Nat
/-- error: cannot tell which function `Makes.r._redArg` is: the module `Takes` declares one, and Lean's compiler made another one of that name in the module `Makes`, for `Makes.r`. Rename the one that `Takes` declares. -/
#guard_msgs in
#eval ask `Makes.r._redArg
/-- error: cannot tell which function `Both.r._redArg` is: the module `Both` declares one, and Lean's compiler made another one of that name there, for `Both.r`. Rename the one that `Both` declares. -/
#guard_msgs in
#eval ask `Both.r._redArg

/-! A function that is passed on is its boxed version, the module's own of which can't be told either. -/
unsafe def askTooUnsafe (f : Lean.Name) : Lean.CoreM UInt8 := do return (← Lean.evalConst (UInt8 → UInt8) f) 0
@[implemented_by askTooUnsafe] opaque askToo (f : Lean.Name) : Lean.CoreM UInt8
/-- error: cannot tell which function `Both.b._boxed` is: the module `Both` declares one, and Lean's compiler made another one of that name there, for `Both.b`. Rename the one that `Both` declares. -/
#guard_msgs in
#eval askToo `Both.b
/-- info: 1 -/
#guard_msgs in
#eval askToo `Makes.b

/-! Names of one function: what the modules' own code calls is theirs. -/
theorem right : (Makes.all 0, Takes.all 0) = ((1, 1, [7], "zero"), (100, 100, 100, "not zero")) := by native_decide
theorem right_too : Makes.b 0 = 1 ∧ Makes.fs.map (· 0) = [7] ∧ Makes.word 0 = "zero" ∧ Both.clear 4 = 8 := by native_decide
theorem right_often : Makes.often 200001 0 = 65 ∧ Takes.often 5001 0 = 100 := by native_decide
theorem right_alone : Takes.later._redArg 0 = 100 ∧ [[5]].map Takes.later._boxed = [[78, 5]] := by native_decide
/-- info: 100 -/
#guard_msgs in
#eval ask `Takes.later._redArg
