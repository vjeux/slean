import Std.Time
/-!
`Std.Time`'s instances as values, handed to a function that isn't compiled anew for each: then it's the instance's own function that answers, which
nothing else asks. `x - y` of two `DateTime`s ended slean's process there, since that function took the wrong field.
(specs/002-port-structure/spec.md, FR36)
-/
open Std.Time

@[noinline, nospecialize] def plus {α β γ : Type} (i : HAdd α β γ) (xs : List α) (ys : List β) : List γ := xs.flatMap fun x => ys.map (i.hAdd x)
@[noinline, nospecialize] def minus {α β γ : Type} (i : HSub α β γ) (xs : List α) (ys : List β) : List γ := xs.flatMap fun x => ys.map (i.hSub x)
@[noinline, nospecialize] def times {α β γ : Type} (i : HMul α β γ) (xs : List α) (ys : List β) : List γ := xs.flatMap fun x => ys.map (i.hMul x)
@[noinline, nospecialize] def order {α : Type} (i : Ord α) (xs : List α) : List Ordering := xs.flatMap fun x => xs.map (i.compare x)
@[noinline, nospecialize] def shown {α : Type} (i : Repr α) (xs : List α) : List String := xs.map fun x => (i.reprPrec x 0).pretty
@[noinline, nospecialize] def inParens {α : Type} (i : Repr α) (xs : List α) : List String := xs.map fun x => (i.reprPrec x 1024).pretty
@[noinline, nospecialize] def text {α : Type} (i : ToString α) (xs : List α) : List String := xs.map i.toString

def seconds : List Int := [0, 1, -1, 1709164800, -86401, 2 ^ 40]
def stamps : List Timestamp := Timestamp.ofNanosecondsSinceUnixEpoch 1700000000000000007 :: seconds.map fun s => .ofSecondsSinceUnixEpoch (.ofInt s)
set_option format.width 100000
def zone : TimeZone := { offset := .ofSeconds (.ofInt 5400), name := "Asia/Somewhere", abbreviation := "SW", isDST := false }
def dates : List DateTime := (stamps.map (DateTime.ofTimestampWithZone · .UTC)) ++ (stamps.take 3).map (DateTime.ofTimestampWithZone · zone)
def plains : List PlainDateTime := dates.map (·.toPlainDateTime)
def days : List PlainDate := plains.map (·.date)
def hours : List PlainTime := plains.map (·.time)
def spans : List Duration := Duration.ofNanoseconds 1500000001 :: Duration.ofNanoseconds (-7) :: seconds.map fun s => .ofSeconds (.ofInt s)

-- a duration between two moments, days and wall times
#eval minus DateTime.instHSubDuration dates dates
#eval minus PlainDateTime.instHSubDuration plains plains
#eval minus PlainDate.instHSubDuration days days
#eval minus Timestamp.instHSubDuration_1 stamps stamps
#eval minus WallTime.instHSubDuration_1 (plains.map (·.toWallTime)) (plains.map (·.toWallTime))
-- a moment and a duration
#eval plus DateTime.instHAddDuration dates spans
#eval minus DateTime.instHSubDuration_1 dates spans
#eval plus PlainDateTime.instHAddDuration plains spans
#eval plus Duration.instHAddPlainTime hours spans
#eval minus Duration.instHSubPlainTime hours spans
#eval times Duration.instHMulInt seconds spans
#eval times Duration.instHMulInt_1 spans seconds
-- the order
#eval order instOrdPlainDate days
#eval order instOrdPlainTime hours
#eval order instOrdPlainDateTime plains
#eval order instOrdDuration spans
#eval order instOrdTimestamp stamps
#eval order instOrdWallTime (plains.map (·.toWallTime))
-- the texts
#eval shown DateTime.instRepr dates
#eval inParens DateTime.instRepr dates
#eval shown PlainDateTime.instRepr plains
#eval shown PlainDate.instRepr days
#eval shown PlainTime.instRepr hours
#eval (shown instReprDuration_1 spans, shown instReprTimestamp_1 stamps, shown instReprWallTime_1 (plains.map (·.toWallTime)))
#eval (text instToStringDuration spans, text instToStringTimestamp stamps, text instToStringWallTime (plains.map (·.toWallTime)))
