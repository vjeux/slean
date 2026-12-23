import Lean
open Lean

/-!
spec 001 FR1 (same messages): Lean.Data.Json's ports, `Basic`, `Printer`, `Parser` and
`FromToJson` (`Basic` and `Extra`), against the reference's output.
- `JsonNumber`'s instances: `Repr`, `ToString`, `Ord`, `<`, `OfScientific`, `Neg`, and the floats.
- `Json`'s `BEq` and `Hashable`, and the coercions.
- The printer: escaping, compact and pretty output.
- The parser: whole documents and single combinators, errors with their offsets.
- `FromJson`/`ToJson` for the library's types. Decoding errors show the JSON value through
  `toString`, the pretty printer.
-/

def showR (r : Except String Json) : String :=
  match r with
  | .ok j => s!"ok {j.compress}"
  | .error e => s!"error {e}"

def parseOrNull (s : String) : Json := (Json.parse s).toOption.getD .null

-- JsonNumber
#eval (repr (JsonNumber.mk (-12) 3), repr (JsonNumber.mk 5 0))
#eval [JsonNumber.mk 1234 2, JsonNumber.mk (-5) 0, JsonNumber.mk 1 12, JsonNumber.mk 0 7].map toString
#eval compare (JsonNumber.mk 15 1) (JsonNumber.mk 150 2)
#eval compare (JsonNumber.mk 15 1) (JsonNumber.mk 2 0)
#eval compare (JsonNumber.mk (-3) 0) (JsonNumber.mk (-2) 0)
#eval decide (JsonNumber.mk 1 0 < JsonNumber.mk 11 1)
#eval ((1.25 : JsonNumber), (125e3 : JsonNumber), -(JsonNumber.mk 7 1), (default : JsonNumber))
#eval [JsonNumber.mk 15 1, JsonNumber.mk (-25) 2, JsonNumber.mk 1 400].map JsonNumber.toFloat
#eval [(0.0 : Float), -0.0, 1.5, -2.75, 1e300, 3.0e-20, 0.0/0.0, 1.0/0.0, -1.0/0.0].map fun x =>
  match JsonNumber.fromFloat? x with
  | .inl s => s
  | .inr n => toString n

-- Json's BEq and Hashable
#eval parseOrNull "{\"a\": [1, 2.0], \"b\": null}" == parseOrNull "{\"b\": null, \"a\": [1, 2.0]}"
#eval parseOrNull "{\"a\": 1}" == parseOrNull "{\"a\": 1, \"b\": 2}"
#eval parseOrNull "[1, 2]" == parseOrNull "[1, 2, 3]"
#eval parseOrNull "1.0" == parseOrNull "1.00"
#eval hash (parseOrNull "{\"a\": [1, true, \"x\"]}") == hash (parseOrNull "{\"a\": [1, true, \"x\"]}")
#eval [hash Json.null, hash (Json.bool true), hash (Json.str "s"), hash (parseOrNull "[[], {}]")]
#eval ((5 : Json), ((7 : Nat) : Json), ((-7 : Int) : Json), ("s" : Json), (true : Json)).1.compress

-- The printer
#eval Json.escape "plain"
#eval Json.escape "q\"b\\n\nr\rt\tz\x01é😀"
#eval Json.renderString "a\"b" "acc:"
#eval (parseOrNull "{\"k\": [1, {\"x\": \"y\\n\"}, null, false], \"e\": {}, \"a\": []}").compress
#eval (parseOrNull "{\"k\": [1, {\"x\": \"y\\n\"}, null, false], \"e\": {}, \"a\": []}").pretty
#eval (parseOrNull "[\"aaaaaaaaaaaaaaaaaaaa\", \"bbbbbbbbbbbbbbbbbbbbbbbb\", \"cccccccccccccccccccccccc\", 1]").pretty 30
#eval toString (parseOrNull "{\"b\": 1, \"a\": [2, 3]}")
#eval format (parseOrNull "{\"b\": 1, \"a\": [2, 3]}")

-- The parser
#eval ["null", " true ", "[1, -2.50, 3e2, 4E-2, 5e+1]", "{\"a\": {\"b\": []}}", "\"\\u00e9\\ud83d\\ude00\\ud800x\\udc00\"",
       "[1, 2", "{\"a\": 1, \"a\": 2}", "01", "-", "1.", "1.e5", "\"\\x\"", "\"a\nb\"", "[1,]", "{\"a\" 1}", "1e100001",
       "tru", "nul", "[] x", "", "{\"a\": 1,}", "\"\\u12G4\""].map fun s => showR (Json.parse s)
#eval (Json.Parser.num.run "-12.5e3").map toString
#eval (Json.Parser.natNumDigits.run "00120")
#eval (Json.Parser.natNonZero.run "0")
#eval (Json.Parser.natMaybeZero.run "x")
#eval (Json.Parser.numSign.run "-1", Json.Parser.numSign.run "+1")
#eval (Json.Parser.str.run "abc\\\"d\" tail")
#eval (Json.Parser.strCore "pre-" |>.run "x\"")
#eval (Json.Parser.escapedChar.run "u0041", Json.Parser.hexChar.run "g")
#eval (Json.Parser.natCore 7 |>.run "123", Json.Parser.natCoreNumDigits 1 1 |>.run "05")
#eval (Json.Parser.anyCore 2 |>.run "[1, {\"a\": null}]").map Json.compress
#eval (Json.Parser.anyCore 1 |>.run "[1, {\"a\": null}]").map Json.compress
#eval (Json.Parser.anyCore 0 |>.run "1").map Json.compress
#eval (Json.Parser.any.run "  {}  ").map Json.compress
#eval (Json.Parser.exponent (JsonNumber.mk 5 0) |>.run "e-3").map toString
#eval (Json.Parser.lookahead (· = 'x') "an x" |>.run "y")

-- FromJson and ToJson
#eval (fromJson? (parseOrNull "{\"a\": [1, 2]}") : Except String (Array Nat))
#eval (fromJson? (parseOrNull "[1, \"x\"]") : Except String (List Nat))
#eval (fromJson? (parseOrNull "[1, [2, 3]]") : Except String (Nat × Nat))
#eval (fromJson? (parseOrNull "[1, 2]") : Except String (Option (Array Nat)))
#eval (fromJson? Json.null : Except String (Option Nat))
#eval (fromJson? (parseOrNull "\"a.b\"") : Except String Name)
#eval (fromJson? (parseOrNull "\"\"") : Except String Name)
#eval (fromJson? (parseOrNull "[1]") : Except String Name)
#eval (fromJson? (parseOrNull "\"18446744073709551616\"") : Except String UInt64)
#eval (fromJson? (parseOrNull "\"18446744073709551615\"") : Except String UInt64)
#eval (fromJson? (parseOrNull "\"12\"") : Except String USize)
#eval (fromJson? (parseOrNull "[\"12\"]") : Except String USize)
#eval ["\"Infinity\"", "\"-Infinity\"", "\"NaN\"", "2.5", "\"x\""].map fun s =>
  (fromJson? (parseOrNull s) : Except String Float)
#eval (fromJson? (parseOrNull "{}") : Except String Unit)
#eval (fromJson? (parseOrNull "{\"x\": [1, 2]}") : Except String Unit)
#eval (fromJson? (parseOrNull "[1, {\"a\": 2}]") : Except String Empty).isOk
#eval match (fromJson? (parseOrNull "[1, {\"a\": 2}]") : Except String Empty) with
  | .error e => e
  | .ok _ => "ok"
#eval (fromJson? (parseOrNull "\"x\"") : Except String String.Slice).map (·.copy)
#eval (fromJson? (parseOrNull "\"dir/f.lean\"") : Except String System.FilePath)
#eval (fromJson? (parseOrNull "{\"x\": 1, \"y.z\": 2, \"[anonymous]\": 3}") : Except String (NameMap Nat)).map (·.toList)
#eval (fromJson? (parseOrNull "{\"\": 1}") : Except String (NameMap Nat)).map (·.toList)
#eval (fromJson? (parseOrNull "[1]") : Except String (NameMap Nat)).map (·.toList)
#eval (fromJson? (parseOrNull "-3") : Except String Int)
#eval (fromJson? (parseOrNull "3.5") : Except String Nat)
#eval (fromJson? (parseOrNull "3.5") : Except String Int)
#eval (fromJson? (parseOrNull "7") : Except String JsonNumber).map toString
#eval (fromJson? (parseOrNull "{\"q\": 1}") : Except String Json).map Json.compress
#eval (toJson #[1, 2], toJson [some 1, none], toJson (3, "x"), toJson `a.b, toJson (5 : USize),
  toJson (6 : UInt64), toJson (2.5 : Float), toJson (0.0/0.0 : Float), toJson (), toJson (-4 : Int),
  toJson "s".toSlice, toJson (System.FilePath.mk "p/q"), toJson true).1.compress
#eval [toJson #[1, 2], toJson [some 1, none], toJson (3, "x"), toJson `a.b, toJson (5 : USize),
  toJson (6 : UInt64), toJson (2.5 : Float), toJson (0.0/0.0 : Float), toJson (), toJson (-4 : Int),
  toJson "s".toSlice, toJson (System.FilePath.mk "p/q"), toJson true, toJson (JsonNumber.mk 15 1)].map Json.compress
#eval let m : NameMap Nat := ((∅ : NameMap Nat).insert `b 2).insert `a 1
  (toJson m).compress
#eval (Json.toStructured? #[1, 2]).map (toJson ·) |>.map Json.compress
#eval (Json.toStructured? (5 : Nat)).map (toJson ·) |>.map Json.compress
#eval (toJson (Std.TreeMap.ofList [("b", 2), ("a", 1), ("c", 3)] compare : Std.TreeMap String Nat compare)).compress
#eval (fromJson? (parseOrNull "{\"b\": 2, \"a\": 1}") : Except String (Std.TreeMap String Nat compare)).map (·.toList)
#eval (fromJson? (parseOrNull "{\"b\": \"x\", \"a\": 1}") : Except String (Std.TreeMap String Nat compare)).map (·.toList)
#eval (fromJson? (parseOrNull "[]") : Except String (Std.TreeMap String Nat compare)).map (·.toList)
