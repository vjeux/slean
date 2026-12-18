import Std.Time

/-!
spec 036 FR5: Lean v4.37.0's `HMul` and `HDiv` instances of each unit's `Offset` (Date/Unit/Day.lean,
Date/Unit/Week.lean, Time/Unit/Hour.lean, Millisecond.lean, Minute.lean, Nanosecond.lean,
Second.lean, over Internal/UnitVal.lean's) and of `Duration` (Duration.lean): an offset or a
duration times an `Int` or a `Nat` on either side, and divided by one, rounding toward zero (by zero:
zero). slean ports the instances and their functions to Rust; the output is compared with stock
Lean's.
-/

open Std.Time

/-- The six operations on an offset of `x`, each as its value. -/
def scalings {α : Type} [HMul Int α α] [HMul α Int α] [HMul Nat α α] [HMul α Nat α] [HDiv α Int α]
    [HDiv α Nat α] (val : α → Int) (x : α) : List Int :=
  [val ((3 : Int) * x), val (x * (-3 : Int)), val ((2 : Nat) * x), val (x * (2 : Nat)),
    val (x / (2 : Int)), val (x / (-2 : Int)), val (x / (2 : Nat)), val (x / (0 : Int)),
    val (x / (0 : Nat))]

#eval [7, -7, 0].map fun v => [
  scalings (·.val) (Day.Offset.ofInt v), scalings (·.val) (Week.Offset.ofInt v),
  scalings (·.val) (Hour.Offset.ofInt v), scalings (·.val) (Minute.Offset.ofInt v),
  scalings (·.val) (Second.Offset.ofInt v), scalings (·.val) (Millisecond.Offset.ofInt v),
  scalings (·.val) (Nanosecond.Offset.ofInt v)]

#eval ((Hour.Offset.ofInt 5 : Hour.Offset) * (12345678901234567890 : Int)).val

/-- The four new operations on a duration of `n` nanoseconds, printed. -/
def durationScalings (n : Int) : List String :=
  let d := Duration.ofNanoseconds (Nanosecond.Offset.ofInt n)
  [toString ((3 : Nat) * d), toString (d * (3 : Nat)), toString (d / (2 : Int)),
    toString (d / (-2 : Int)), toString (d / (2 : Nat)), toString (d / (0 : Nat)),
    toString ((-2 : Int) * d), toString (d * (4 : Int))]

#eval [1_500_000_001, -1_500_000_001, 7, 0].map durationScalings
