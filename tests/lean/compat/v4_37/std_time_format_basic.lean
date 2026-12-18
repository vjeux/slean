import Std.Time

/-!
spec 036 FR5: Lean v4.37.0's `Std.Time.Format.Basic`, which slean ports to Rust: the formatter
(`pad`, `padFourDigitYear`, the name tables, the offsets' seconds through `Offset.toIsoString`) and
the parsers (`parseWith`'s `reserve` for adjacent numeric fields, signed four-letter years, zone
ids, the week-based year, the day of the year, the 12-hour clock), through `DateTime.format`,
`GenericFormat.parse`, `GenericFormat.parseBuilder` and the `Std.Time.Format` functions built on
them; the output is compared with stock Lean's.
-/

open Std.Time

def zone (off : Int) (name : String) (abbr : String := "ABR") : TimeZone :=
  TimeZone.ofSeconds name abbr (Second.Offset.ofInt off)

def at' (y : Int) (mo : Month.Ordinal) (d : Day.Ordinal) (h : Hour.Ordinal) (m : Minute.Ordinal)
    (s : Second.Ordinal true) (tz : TimeZone) : DateTime :=
  DateTime.ofPlainDateTimeWithZone
    { date := PlainDate.ofYearMonthDayClip y mo d, time := PlainTime.ofHourMinuteSeconds h m s } tz

def dates : List DateTime := [
  at' 12345 6 15 13 0 0 (zone 0 "UTC" "UTC"),
  at' 0 6 15 0 0 0 (zone 5415 "+01:30:15" "+01:30:15"),
  at' 2026 12 14 9 0 0 (zone (-3615) "Europe/Paris" "CET"),
  at' (-44) 3 15 21 30 45 (zone (-28800) "America/Los_Angeles" "PST"),
  at' 2024 12 31 12 0 0 (zone 19800 "Asia/Kolkata" "IST")
]

def formats : List String := [
  "uuuu yyyy YYYY uu u y Y", "aaaa a aaaaa b bbbb B BBBB",
  "G GGGG GGGGG Q QQ QQQ QQQQ QQQQQ q",
  "O OOOO x xx xxx xxxx xxxxx X XX XXX XXXX XXXXX",
  "Z ZZ ZZZ ZZZZ ZZZZZ",
  "V VV z zzzz v vvvv",
  "EEEEEE eeeeee cccccc E e c",
  "D w W F h K k H",
  "uuuu-MM-dd'T'HH:mm:ss.SSSXXX"
]

#eval dates.map fun d => formats.map d.format

#eval dates.map fun d =>
  (d.toISO8601String, d.toLeanDateTimeWithZoneString, d.toLeanDateTimeWithIdentifierString)

#eval [PlainDate.ofYearMonthDayClip 12345 6 15, PlainDate.ofYearMonthDayClip (-12345) 1 2,
  PlainDate.ofYearMonthDayClip 999 12 31].map (·.toLeanDateString)

#eval [0, 5415, -5415, -3615, 19800, -28800, 59].map fun s =>
  let o := TimeZone.Offset.ofSeconds (Second.Offset.ofInt s)
  (o.toIsoString true, o.toIsoString false)

/-- `GenericFormat.parse` of `input` by `spec`, the date with its zone. -/
def parse (spec input : String) : String :=
  match (GenericFormat.spec spec : Except String (GenericFormat .any)) with
  | .error e => s!"spec error: {e}"
  | .ok f =>
    match f.parse input with
    | .ok d => s!"{d.toLeanDateTimeWithZoneString} {d.timezone.name}|{d.timezone.abbreviation}"
    | .error e => s!"error: {e}"

-- Adjacent numeric fields, signed years past four digits, unsigned years.
#eval [("uuuuMMdd", "20261214"), ("uMMdd", "20261214"), ("uMMdd", "123451214"),
  ("uMMdd", "1214"), ("uuuu-MM-dd", "+12345-01-02"), ("uuuu-MM-dd", "-0044-03-15"),
  ("yyyy-MM-dd", "+12345-01-02"), ("yyyy-MM-dd", "-1234-01-01"), ("yMMdd", "20261214"),
  ("uuuuMMddHHmm", "202612140930"), ("yyMMdd", "261214"), ("uuuuuu-MM", "002026-12"),
  ("u-M-d", "2026-1-5"), ("uuuu-M-d", "+2026-1-5"), ("yyyy G", "0044 BC"),
  ("uuuu-MM-dd'T'HH:mm:ss.SSS", "2026-12-14T09:30:15.123"),
  ("uuuu-MM-dd HH:mm:ss.SSSSSSSSS", "2026-12-14 09:30:15.000000042"),
  ("uuuuMMddHHmmssSSS", "20261214093015123")].map fun (s, i) => parse s i

-- Week-based years, days of the year.
#eval [("YYYY-'W'ww-e", "2026-W51-2"), ("YYYY-'W'ww", "2026-W01"), ("YYYY-'W'ww", "2026-W53"),
  ("YYYY-MM-dd", "2025-12-31"), ("YYYY-MM-dd", "2026-12-31"), ("YYYY-MM-dd", "2027-01-01"),
  ("YYYY", "2026"), ("YYYY-'W'ww-EEE", "2026-W10-Fri"), ("uuuu-DDD", "2024-366"),
  ("uuuu-DDD", "2023-366"), ("uuuu-D", "2026-45"), ("DDD", "032")].map fun (s, i) => parse s i

-- The 12-hour clock and its markers.
#eval [("hh:mm a", "12:30 AM"), ("hh:mm a", "12:30 PM"), ("KK:mm a", "11:30 PM"),
  ("hh:mm", "03:00"), ("KK:mm", "11:00"), ("kk:mm", "24:00"), ("kk:mm", "13:00"),
  ("hh:mm B", "10:00 at night"), ("hh:mm B", "02:00 at night"), ("hh:mm B", "05:00 in the evening"),
  ("h:mm b", "12:00 noon"), ("h:mm b", "12:00 midnight"), ("hh:mm aaaa", "09:15 post meridiem"),
  ("hh:mm aaaaa", "09:15 p"), ("HH:mm a", "09:15 PM")].map fun (s, i) => parse s i

-- Zone ids, names and offsets.
#eval [("uuuu-MM-dd VV", "2026-01-01 GMT+05:30"), ("uuuu-MM-dd VV", "2026-01-01 Greenwich Mean Time"),
  ("uuuu-MM-dd VV", "2026-01-01 Europe/Paris"), ("uuuu-MM-dd VV", "2026-01-01 +01:30:15"),
  ("uuuu-MM-dd z", "2026-01-01 -08:00"), ("uuuu-MM-dd zzzz", "2026-01-01 Pacific"),
  ("uuuu-MM-dd v", "2026-01-01 PST"), ("uuuu-MM-dd vvvv", "2026-01-01 America/Los_Angeles"),
  ("uuuu-MM-dd O", "2026-01-01 GMT"), ("uuuu-MM-dd O", "2026-01-01 GMT+1"),
  ("uuuu-MM-dd O", "2026-01-01 GMT+1:30:15"), ("uuuu-MM-dd OOOO", "2026-01-01 GMT"),
  ("uuuu-MM-dd OOOO", "2026-01-01 GMT+01:30:15"), ("uuuu-MM-dd x", "2026-01-01 +01"),
  ("uuuu-MM-dd xxx", "2026-01-01 +01:30:15"), ("uuuu-MM-dd xxxxx", "2026-01-01 +01:30"),
  ("uuuu-MM-dd XXX", "2026-01-01 Z"), ("uuuu-MM-dd XXX", "2026-01-01 -08:00:15"),
  ("uuuu-MM-dd Z", "2026-01-01 +013015"), ("uuuu-MM-dd Z", "2026-01-01 +0130"),
  ("uuuu-MM-dd ZZZZ", "2026-01-01 GMT"), ("uuuu-MM-dd ZZZZ", "2026-01-01 GMT-08:00"),
  ("uuuu-MM-dd ZZZZZ", "2026-01-01 Z"), ("uuuu-MM-dd ZZZZZ", "2026-01-01 +05:45:30"),
  ("uuuu-MM-dd VV ZZZZZ", "2026-01-01 Asia/Tokyo +09:00")].map fun (s, i) => parse s i

-- `GenericFormat.parseBuilder` and the `Std.Time.Format` parsers built on it.
#eval [TimeZone.Offset.fromOffset "+01:30:15", TimeZone.Offset.fromOffset "-08:00",
  TimeZone.Offset.fromOffset "+0100"].map fun r =>
  match r with
  | .ok o => toString o.second.val
  | .error e => s!"error: {e}"

#eval [TimeZone.fromTimeZone "Europe/Paris +01:00", TimeZone.fromTimeZone "UTC Z",
  TimeZone.fromTimeZone "Greenwich Mean Time +00:00"].map fun r =>
  match r with
  | .ok tz => s!"{tz.name}|{tz.abbreviation}|{tz.offset.second.val}"
  | .error e => s!"error: {e}"

#eval ["12-14-2026", "12-14-+12345", "+12345-01-02", "-0044-03-15", "2026-02-30", "2026-13-01",
  "12-14-26", "12345-01-02"].map fun s =>
  match PlainDate.parse s with
  | .ok d => d.toLeanDateString
  | .error e => s!"error: {e}"

#eval ["2026-12-14T09:00:00+01:30", "2026-12-14T09:00:00Z", "+12345-12-14T09:00:00-08:00",
  "2026-12-14T09:00:00+01:30:15", "2026-12-14T09:00:00"].map fun s =>
  match DateTime.fromISO8601String s with
  | .ok d => d.toISO8601String
  | .error e => s!"error: {e}"
