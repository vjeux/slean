import Lean
import Std.Time
open Lean Elab Term Std.Time Std.Time.TimeZone Std.Time.Internal
open Std.Internal.Parsec Std.Internal.Parsec.String

/-!
spec 002 FR37: `Std.Time`'s compiled code is slean-init's Rust, and its `Int`s and `Nat`s are Lean's
at every size: a year, a day, an offset, a duration, a count. It read them as 64-bit numbers. One
past those became 0 (the year 18446744073709553640 printed as `0000`), wrapped, or ended slean with a
panic (2^53 + 1 milliseconds added to a time), and `native_decide` proved `False` with the wrong
answers.

`check n` prints what each family of functions gives at `n`, on both sides of each limit a machine
integer has. Everything prints what reference Lean prints.
-/

/-! What `native_decide` proved, one for each way a number was lost: a year read as 0, an offset read
as 0, days computed in 64 bits, a number of digits cut. -/

example : (PlainDate.ofYearMonthDayClip 18446744073709553640 2 30).toLeanDateString = "0000-02-29" := by
  native_decide
example : Offset.toIsoString ⟨⟨-(2^128 + 1)⟩⟩ true = "+00:00" := by native_decide
example : (TransitionSpec.toEpochDay (.julian0 ⟨0, by decide⟩) (2^63 : Int)).val = -719528 := by native_decide

def shD (p : PlainDate) := s!"{p.year.toInt}/{p.month.val}/{p.day.val}"
def shT (t : PlainTime) := s!"{t.hour.val}:{t.minute.val}:{t.second.val}.{t.nanosecond.val}"
def shQ (q : PlainDateTime) := s!"{shD q.date} {shT q.time}"
def shU (d : Duration) := s!"{d.second.val}+{d.nano.val}"
def shZ (z : DateTime) :=
  s!"{shU z.timestamp.val} {shQ z.toPlainDateTime} {z.timezone.offset.second.val} {z.timezone.name} \
    {z.timezone.abbreviation} {z.timezone.isDST}"
def shE {α} (f : α → String) : Except String α → String
  | .ok a => f a
  | .error e => s!"error: {e}"

def line (name : String) (xs : List String) : IO Unit := IO.println s!"{name}: {" | ".intercalate xs}"

def dates (p : PlainDate) (n : Int) : IO Unit := do
  line s!"date {shD p}" [shD (p.addDays ⟨n⟩), shD (p.subDays ⟨n⟩), shD (p.addWeeks ⟨n⟩), shD (p.subWeeks ⟨n⟩),
    shD (p.addDays ⟨1⟩), shD (p.subDays ⟨1⟩), shD (p.addMonthsClip n), shD (p.subMonthsRollOver n),
    shD (p.addYearsClip n), shD (p.subYearsRollOver n), shD (p.withYearRollOver n)]
  line "  parts" [toString p.toEpochDay.val, toString p.weekday.toOrdinal.val, toString p.dayOfYear.val,
    toString p.weekOfYear.val, toString p.weekYear.toInt, toString p.weekOfMonth.val, toString p.inLeapYear,
    toString p.alignedWeekOfMonth.val, shD (p.withWeekday .thursday)]
  line "  text" [toString p, (repr p).pretty, p.toLeanDateString, p.toSQLDateString, p.toAmericanDateString,
    shU (p - PlainDate.ofYearMonthDayClip 1970 1 1), shU (PlainDate.ofYearMonthDayClip n 7 4 - p)]

def times (t : PlainTime) (n : Int) : IO Unit := do
  line s!"time {shT t}" [shT (t.addHours ⟨n⟩), shT (t.subHours ⟨n⟩), shT (t.addMinutes ⟨n⟩), shT (t.subMinutes ⟨n⟩),
    shT (t.addSeconds ⟨n⟩), shT (t.subSeconds ⟨n⟩), shT (t.addMilliseconds ⟨n⟩), shT (t.subMilliseconds ⟨n⟩),
    shT (t.addNanoseconds ⟨n⟩), shT (t.subNanoseconds ⟨n⟩), shT (t + Duration.ofNanoseconds ⟨n⟩),
    shT (t - Duration.ofNanoseconds ⟨n⟩), toString t, t.toLeanTime24Hour]

def dateTimes (q : PlainDateTime) (n : Int) : IO Unit := do
  line s!"datetime {shQ q}" [shQ (q.addWeeks ⟨n⟩), shQ (q.subWeeks ⟨n⟩), shQ (q.addDays ⟨n⟩), shQ (q.subDays ⟨n⟩),
    shQ (q.addHours ⟨n⟩), shQ (q.subHours ⟨n⟩), shQ (q.addMinutes ⟨n⟩), shQ (q.subMinutes ⟨n⟩),
    shQ (q.addSeconds ⟨n⟩), shQ (q.subSeconds ⟨n⟩), shQ (q.addMilliseconds ⟨n⟩), shQ (q.subMilliseconds ⟨n⟩),
    shQ (q.addNanoseconds ⟨n⟩), shQ (q.subNanoseconds ⟨n⟩), shQ (q + Duration.ofNanoseconds ⟨n⟩)]
  line "  text" [toString q, (repr q).pretty, q.toLeanDateTimeString, q.toAscTimeString, q.toLongDateFormatString,
    q.toDateTimeString, (repr q.toWallTime).pretty, shU (q - PlainDateTime.mk (.ofYearMonthDayClip n 7 4) q.time)]

def formats : List String := [
  "G GGGG GGGGG", "y yy yyyy yyyyy yyyyyyyyyyyyyyyyyyyyyyyy", "u uu uuuu uuuuu uuuuuuuuuuuuuuuuuuuuuuuu",
  "Y YY YYYY YYYYY", "D DDD M MM MMM MMMM MMMMM L d dd Q QQQ q", "w ww W E EEEE EEEEE e ee c F",
  "a b B h hh K KK k kk H HH m mm s ss", "S SSS SSSSSSSSS A AAAAAAAAAAAA n nnnnnnnnnnnn N NNNNNNNNNNNNNNNNNN",
  "VV z zzzz v vvvv", "O OOOO X XX XXX XXXX XXXXX", "x xx xxx xxxx xxxxx Z ZZZZ ZZZZZ"]

def zoned (z : DateTime) (n : Int) : IO Unit := do
  line "zoned" [shZ z, shZ (z.addWeeks ⟨n⟩), shZ (z.subWeeks ⟨n⟩), shZ (z.addDays ⟨n⟩), shZ (z.subDays ⟨n⟩),
    shZ (z.addHours ⟨n⟩), shZ (z.subHours ⟨n⟩), shZ (z.addMinutes ⟨n⟩), shZ (z.subMinutes ⟨n⟩),
    shZ (z.addSeconds ⟨n⟩), shZ (z.subSeconds ⟨n⟩), shZ (z.addMilliseconds ⟨n⟩), shZ (z.subMilliseconds ⟨n⟩),
    shZ (z.addNanoseconds ⟨n⟩), shZ (z.subNanoseconds ⟨n⟩), shZ (z + Duration.ofNanoseconds ⟨n⟩),
    shZ (z - Duration.ofNanoseconds ⟨n⟩)]
  line "  text" [toString z, (repr z).pretty, z.toISO8601String, z.toLeanDateTimeWithZoneString,
    z.toLeanDateTimeWithIdentifierString, z.toRFC822String, z.toRFC850String, z.toHTTPDateString,
    z.toDateTimeWithZoneString, shD z.toPlainDate]
  for f in formats do line s!"  {f}" [z.format f]

def durations (n : Int) : IO Unit := do
  for d in [Duration.ofNanoseconds ⟨n⟩, Duration.ofSeconds ⟨n⟩, Duration.ofNanoseconds ⟨-1500000001⟩] do
    line s!"duration {shU d}" [toString d, (repr d).pretty, shU (d.addWeeks ⟨n⟩), shU (d.subWeeks ⟨n⟩),
      shU (d.addDays ⟨n⟩), shU (d.subDays ⟨n⟩), shU (d.addHours ⟨n⟩), shU (d.subHours ⟨n⟩), shU (d.addMinutes ⟨n⟩),
      shU (d.subMinutes ⟨n⟩), shU (d.addSeconds ⟨n⟩), shU (d.subSeconds ⟨n⟩), shU (d.addMilliseconds ⟨n⟩),
      shU (d.subMilliseconds ⟨n⟩), shU (d.addNanoseconds ⟨n⟩), shU (d.subNanoseconds ⟨n⟩), shU (n * d), shU (d * n),
      shU (d + d), shU (d - Duration.ofSeconds ⟨n⟩)]
    let s := Timestamp.ofDurationSinceUnixEpoch d
    line "  timestamp" [toString s, (repr s).pretty, shU (s.addWeeks ⟨n⟩).val, shU (s.subWeeks ⟨n⟩).val,
      shU (s.addDays ⟨n⟩).val, shU (s.subDays ⟨n⟩).val, shU (s.addHours ⟨n⟩).val, shU (s.subHours ⟨n⟩).val,
      shU (s.addMinutes ⟨n⟩).val, shU (s.subMinutes ⟨n⟩).val, shU (s.addSeconds ⟨n⟩).val, shU (s.subSeconds ⟨n⟩).val,
      shU (s.addMilliseconds ⟨n⟩).val, shU (s.subMilliseconds ⟨n⟩).val, shU (s.addNanoseconds ⟨n⟩).val,
      shU (s.subNanoseconds ⟨n⟩).val, shU (s.addDuration d).val, shU (s.subDuration (Duration.ofSeconds ⟨n⟩)).val,
      shU (s - Timestamp.ofSecondsSinceUnixEpoch ⟨n⟩)]
    let w := WallTime.ofDuration d
    line "  wall" [toString w, (repr w).pretty, shU (w.addWeeks ⟨n⟩).val, shU (w.subWeeks ⟨n⟩).val,
      shU (w.addDays ⟨n⟩).val, shU (w.subDays ⟨n⟩).val, shU (w.addHours ⟨n⟩).val, shU (w.subHours ⟨n⟩).val,
      shU (w.addMinutes ⟨n⟩).val, shU (w.subMinutes ⟨n⟩).val, shU (w.addSeconds ⟨n⟩).val, shU (w.subSeconds ⟨n⟩).val,
      shU (w.addMilliseconds ⟨n⟩).val, shU (w.subMilliseconds ⟨n⟩).val, shU (w.addNanoseconds ⟨n⟩).val,
      shU (w.subNanoseconds ⟨n⟩).val, shU (w.addDuration d).val, shU (w.subDuration (Duration.ofSeconds ⟨n⟩)).val,
      shU (w - WallTime.ofSeconds ⟨n⟩), shQ (PlainDateTime.ofWallTime w), shD (PlainDate.ofWallTime w),
      shT (PlainTime.ofWallTime w)]

def offsets (n : Int) : IO Unit := do
  let d : Day.Offset := ⟨n⟩; let w : Week.Offset := ⟨n⟩; let h : Hour.Offset := ⟨n⟩; let m : Minute.Offset := ⟨n⟩
  let s : Second.Offset := ⟨n⟩; let ms : Millisecond.Offset := ⟨n⟩; let ns : Nanosecond.Offset := ⟨n⟩
  line "offsets" [toString (d + w).val, toString (w - ns).val, toString (h + ns).val, toString (m - ms).val,
    toString (s + d).val, toString (ms + w).val, toString (ns - w).val, toString w.toDays.val, toString d.toSeconds.val,
    toString h.toSeconds.val, toString m.toSeconds.val, toString (repr s), toString (repr (n : Year.Offset)),
    toString d, toString ms, toString (repr (-ns)), toString (repr (compare d ⟨2^64⟩)),
    toString (repr (compare (n : Month.Offset) (2^63 : Int))), toString (d + d), toString (d - ⟨2^63⟩),
    toString (repr (Year.Offset.era n)), Offset.toIsoString ⟨⟨n⟩⟩ true, Offset.toIsoString ⟨⟨n⟩⟩ false]

def mwd (m w d : Int) (h1 : 1 ≤ m ∧ m ≤ 12 := by decide) (h2 : 1 ≤ w ∧ w ≤ 5 := by decide)
    (h3 : 1 ≤ d ∧ d ≤ 7 := by decide) : TransitionSpec := .mwd ⟨m, h1⟩ ⟨w, h2⟩ ⟨d, h3⟩
def specs : List TransitionSpec :=
  [mwd 3 5 7, mwd 10 5 1, mwd 2 1 4, mwd 2 4 4, mwd 12 3 6, .julian ⟨60, by decide⟩, .julian ⟨59, by decide⟩,
   .julian ⟨365, by decide⟩, .julian0 ⟨59, by decide⟩, .julian0 ⟨365, by decide⟩]
def rule (a b : TransitionSpec) (t s d : Int) : RecurringRule :=
  { stdName := "STD", stdOffset := ⟨⟨s⟩⟩,
    dst := some { name := "DST", offset := ⟨⟨d⟩⟩, start := some ⟨a, ⟨t⟩⟩, end_ := some ⟨b, ⟨7200⟩⟩ } }
def ltt (o : Int) (n : String) : LocalTimeType := ⟨⟨⟨o⟩⟩, false, n, .wall, .ut, n⟩
/-- A zone of offset `o` with transitions at the second `n` and a day later, then the rule `r`. -/
def zone (n o : Int) (r : Option RecurringRule) : ZoneRules :=
  { initialLocalTimeType := ltt o "LMT",
    transitions := #[⟨⟨n⟩, ltt 3600 "ONE"⟩, ⟨⟨n + 86400⟩, ltt (-3600) "TWO"⟩], transitionRule := r }

def zones (n : Int) : IO Unit := do
  line "spec days" (specs.map fun s => toString (s.toEpochDay n).val)
  for r in [rule (mwd 3 5 7) (mwd 10 5 1) 7200 3600 7200, rule (mwd 10 1 7) (mwd 4 1 7) n (-n) n,
      rule (.julian ⟨60, by decide⟩) (.julian0 ⟨300, by decide⟩) (-3600) n 3600] do
    for off in [0, 86400 * 100, 86400 * 200, 86400 * 300] do
      let z := r.timezoneAt (Timestamp.ofSecondsSinceUnixEpoch ⟨n + off⟩)
      line s!"rule {off}" [z.name, toString z.offset.second.val, toString z.isDST]
    for zr in [zone n 0 (some r), zone (-n) n (some r), zone n n none] do
      for off in [-1, 0, 3600, 86399, 86400, 86400 * 180] do
        let t := zr.findLocalTimeTypeForTimestamp (Timestamp.ofSecondsSinceUnixEpoch ⟨n + off⟩)
        let u := zr.findLocalTimeTypeForWallTime (WallTime.ofNanoseconds ⟨(n + off) * 1000000000 - 1⟩)
        line s!"zone {off}" [t.identifier, toString t.gmtOffset.second.val, u.identifier,
          toString u.gmtOffset.second.val, shZ (DateTime.ofTimestamp (Timestamp.ofSecondsSinceUnixEpoch ⟨n + off⟩) zr),
          shZ (DateTime.ofPlainDateTime (PlainDateTime.ofWallTime (WallTime.ofSeconds ⟨n + off⟩)) zr)]

def parses (n : Int) : IO Unit := do
  for t in [s!"{n}-02-28", s!"2024-{n}-28", s!"2024-02-{n}", s!"02-28-{n}", s!"{n}:02:03", s!"10:{n}:03",
      s!"10:02:{n}", s!"10:02:03.{n}", s!"{n}-02-28T10:02:03Z", s!"2024-02-28T10:02:03+{n}",
      s!"2024-02-28T10:02:03.000000004+{n}:00", s!"Mon, 28 Feb {n} 10:02:03 GMT", s!"Wed Feb 28 10:02:03 {n}",
      s!"Wednesday, February 28, {n} 10:02:03"] do
    line s!"parse {t}" [shE shD (PlainDate.parse t), shE shD (PlainDate.fromSQLDateString t),
      shE shD (PlainDate.fromAmericanDateString t), shE shD (PlainDate.fromLeanDateString t),
      shE shT (PlainTime.parse t), shE shT (PlainTime.fromTime24Hour t), shE shT (PlainTime.fromLeanTime24Hour t),
      shE shQ (PlainDateTime.parse t), shE shQ (PlainDateTime.fromAscTimeString t),
      shE shQ (PlainDateTime.fromLongDateFormatString t), shE shZ (DateTime.parse t),
      shE shZ (DateTime.fromISO8601String t), shE shZ (DateTime.fromRFC822String t),
      shE shZ (DateTime.fromHTTPDateString t), shE shZ (DateTime.fromLeanDateTimeWithZoneString t)]
  for f in ["u", "y", "Y", "uuuuu", "A", "N", "e", "D", "n", "SSS", "KK", "XXX", "x", "ZZZZZ"] do
    match (GenericFormat.spec f : Except String (GenericFormat .any)) with
    | .error e => line s!"spec {f}" [e]
    | .ok g => line s!"parse {f}" [shE shZ (g.parse (toString n)), shE shZ (g.parse s!"+{n}")]

/-- Every family of functions, at `n`. -/
def check (n : Int) : IO Unit := do
  let t : PlainTime := .ofHourMinuteSecondsNano 23 59 59 999999999
  for p in [PlainDate.ofYearMonthDayClip 2024 2 29, .ofYearMonthDayClip n 2 29, .ofYearMonthDayClip n 1 1,
      .ofYearMonthDayClip n 12 31, .ofYearMonthDayClip (n + 1 : Int) 7 4, .ofYearMonthDayClip (n + 399 : Int) 3 1] do
    dates p n
    dateTimes (.mk p t) n
  for t in [t, .midnight, .ofSeconds ⟨n⟩] do times t n
  durations n; offsets n; zones n; parses n
  for (y, o) in [((2024 : Int), n), (n, 0), (n, n), (n, -19800), (-44, 5400 - n)] do
    zoned (DateTime.ofPlainDateTime (.mk (.ofYearMonthDayClip y 2 29) t) (ZoneRules.fixedOffsetZone ⟨o⟩)) n

#eval check 59
#eval check (2^53 + 1)
#eval check (2^62)
#eval check (2^63 - 1)
#eval check (2^63)
#eval check (-(2^63 + 1))
#eval check (2^64)
#eval check (-(2^64 + 1))
#eval check (2^127 - 1)
#eval check (-(2^127))
#eval check (2^128 + 5)
#eval check (-(10^45 + 7))

/-! The parsers' private functions (as a file that imports theirs with `import all` calls them), at
counts and bounds past 64 bits. -/

elab "private% " n:ident : term =>
  Meta.mkConstWithFreshMVarLevels (mkPrivateNameCore `Std.Time.Format.Basic n.getId)

def parsed [ToString α] (p : Parser α) (s : String) : String := shE toString (p.run s)
/-- Reads nothing and answers `'x'`. -/
def still : Parser Char := pure 'x'
def digitOf : Parser Char := satisfy Char.isDigit
def between (n m k : Nat) : Parser Int :=
  (fun b : Bounded.LE n m => b.val) <$> (private% Std.Time.parseNatToBounded) (pure k)

#eval parsed ((private% Std.Time.exactlyChars.go) digitOf (2^64 + 3) "" (2^64)) "12345"
#eval parsed ((private% Std.Time.exactlyChars.go) still (2^64 + 3) "a" (2^64 + 1)) "12345"
#eval parsed ((private% Std.Time.exactlyChars.go) still (2^64) "a" (2^64 + 1)) "12345"
#eval parsed ((private% Std.Time.exactlyChars.go) digitOf (2^70) "" 0) "12345"
#eval parsed ((private% Std.Time.exactlyChars.go) digitOf 3 "" 0) "12345"
#eval parsed (between (2^64) (2^64 + 5) (2^64 + 2)) ""
#eval parsed (between (2^64) (2^64 + 5) (2^64 - 1)) ""
#eval parsed (between 0 (2^65) (2^64 + 2)) ""
#eval parsed (between 0 (2^65) (2^65 + 1)) ""
#eval parsed (between (2^64 - 1) (2^64 - 1) (2^64 - 1)) ""
#eval parsed ((private% Std.Time.parseNum) (2^64 + 1)) "123"
#eval parsed ((private% Std.Time.parseFlexibleNum) (2^64 + 1)) "123"
#eval parsed ((private% Std.Time.parseFlexibleNum) 2) "123"
#eval parsed ((private% Std.Time.parseSigned) ((private% Std.Time.parseFlexibleNum) 1)) "-99999999999999999999999999"
