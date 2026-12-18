import Std.Time

/-!
spec 036 FR5: the rest of Lean v4.37.0's Std.Time drift, which slean runs from Rust ports
(`PlainDateTime.ofWallTime`) or from the v4.37 IR: `PlainDateTime.ofWallTime` as
`PlainDate.ofEpochDay` and `PlainTime.ofNanoseconds` (DateTime/PlainDateTime.lean), the month
offsets from `cumulativeDays` (Date/Unit/Month.lean), the locale-aware `PlainDate.format`,
`PlainTime.format` and `PlainDateTime.format` through `formatParts`, `toTime12Hour`'s hour of the
half day and `PlainTime.parse`'s nanoseconds (Format.lean), and the `zoned(…)` notation's offset
identifiers (Notation.lean); the output is compared with stock Lean's.
-/

open Std.Time

-- `PlainDateTime.ofWallTime`: before and after 1970, across leap days and centuries.
#eval [-1_500_000_000, -1, 0, 1, 951_782_400_000_000_000, -62_135_596_800_000_000_000,
  -86_400_000_000_001, 253_402_300_799_999_999_999, -2_208_988_800_000_000_000,
  4_102_444_800_000_000_000, 1_734_318_000_123_456_789].map fun n =>
  let wt := WallTime.ofNanoseconds (Nanosecond.Offset.ofInt n)
  (toString (PlainDateTime.ofWallTime wt), toString (PlainDate.ofWallTime wt),
    toString (PlainDateTime.ofWallTime wt).toWallTime.toNanoseconds.val)

-- The month offsets from the start of the year, in a common and a leap year.
#eval [false, true].map fun leap =>
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Month.Ordinal).map fun m =>
    ((Month.Ordinal.toDays leap m).val, (Month.Ordinal.toHours leap m).val,
      (Month.Ordinal.toMinutes leap m).val, (Month.Ordinal.toSeconds leap m).val)

def date := PlainDate.ofYearMonthDayClip 2026 12 14
def time (h : Hour.Ordinal) (m : Minute.Ordinal) : PlainTime :=
  PlainTime.ofHourMinuteSecondsNano h m 5 42

-- `formatParts`: a date alone, a time alone, both; a field the parts lack is "invalid time".
#eval ["uuuu-MM-dd EEEE", "YYYY 'W'ww e", "QQQ D", "HH:mm", "VV", "uuuu-MM-dd'T'HH:mm:ss.SSS"].map
  fun f => (date.format f, (time 9 30).format f,
    (PlainDateTime.mk date (time 21 30)).format f)

-- The locale: Monday first, four days in the first week.
#eval
  let iso : DateFormat := { DateFormat.enUS with firstDayOfWeek := .monday, minimalDaysInFirstWeek := Internal.Bounded.LE.ofNat 4 (by decide) }
  [PlainDate.ofYearMonthDayClip 2026 1 1, PlainDate.ofYearMonthDayClip 2027 1 1,
    PlainDate.ofYearMonthDayClip 2024 12 30].map fun d =>
    (d.format "YYYY-'W'ww-e" iso, d.format "YYYY-'W'ww-e",
      (PlainDateTime.mk d (time 0 0)).format "YYYY ww e HH" iso)

-- `toTime12Hour`: the hour of the half day (12 for midnight and noon).
#eval [PlainTime.ofHourMinuteSeconds 0 0 0, PlainTime.ofHourMinuteSeconds 0 30 0,
  PlainTime.ofHourMinuteSeconds 1 0 0, PlainTime.ofHourMinuteSeconds 11 59 0,
  PlainTime.ofHourMinuteSeconds 12 0 0, PlainTime.ofHourMinuteSeconds 12 30 0,
  PlainTime.ofHourMinuteSeconds 13 0 0, PlainTime.ofHourMinuteSeconds 23 59 0].map (·.toTime12Hour)

-- `PlainTime.parse`: 12-hour times, 24-hour times, the latter with nanoseconds.
#eval ["09:30:15 PM", "12:00:00 AM", "13:45:30", "13:45:30.123456789", "13:45:30.1", "25:00:00",
  "13:45"].map fun s =>
  match PlainTime.parse s with
  | .ok t => toString t
  | .error e => s!"error: {e}"

-- `zoned(…)` with an offset identifier: a fixed zone, no database lookup.
#eval (zoned("2026-12-14T09:00:00.000000000[+01:30]")).toISO8601String
#eval (zoned("2026-12-14T09:00:00.000000000[GMT-08:00]")).timezone.name
#eval (zoned("2026-12-14T09:00:00.000000000[Greenwich Mean Time]")).toISO8601String
#eval (zoned("2026-12-14T09:00:00.000000000-08:00")).toISO8601String
