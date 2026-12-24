import Lean.Data.Json
/-! spec 002 FR41: `Lean.Json.Parser`'s functions, each called by itself at every place of many short texts: what it
gives, where it stands then, and its errors; and what `Lean.Json` writes of any text. -/
open Lean Std.Internal.Parsec Std.Internal.Parsec.String Lean.Json.Parser

def pieces : List String :=
  ["\"", "\\", "\\u", "d83d", "\\ude00", "00", "0", "1", "9", "-", "+", ".", "e", "E1", "a", "\"a\"", "\"b\":", ":", ",", "[", "]", "{", "}",
    " ", "\t", "\n", "\x0b", "\x00", "true", "null", "é", "😀", "/", "x"]

def obj : Std.TreeMap.Raw String Json := (∅ : Std.TreeMap.Raw String Json).insert "a" (1 : Nat) |>.insert "k" .null

def shown {α} [Repr α] (p : Parser α) (s : String) (pos : s.Pos) : String :=
  match p ⟨s, pos⟩ with
  | .success it a => s!"{it.2.offset.byteIdx} {repr a}"
  | .error it e => s!"{it.2.offset.byteIdx} error {e}"

instance : Repr JsonNumber := ⟨fun n _ => s!"{n.mantissa}e-{n.exponent}"⟩
instance : Repr Json := ⟨fun j _ => j.compress⟩

def parsers : List (String × ((s : String) → s.Pos → String)) :=
  [("hexChar", shown hexChar), ("finishSurrogatePair", shown (finishSurrogatePair 0xd83d)), ("escapedChar", shown escapedChar),
    ("strCore", shown (strCore "né")), ("str", shown str), ("natCore", shown (natCore 7)), ("natCoreNumDigits", shown (natCoreNumDigits 7 2)),
    ("lookahead", shown (lookahead (fun c => c == 'a' || c == 'é') "a letter")), ("natNonZero", shown natNonZero), ("natNumDigits", shown natNumDigits),
    ("natMaybeZero", shown natMaybeZero), ("numSign", shown numSign), ("nat", shown nat), ("numWithDecimals", shown numWithDecimals),
    ("exponent", shown (exponent ⟨-12, 1⟩)), ("num", shown num), ("arrayCore", shown (arrayCore 0 #[.null])),
    ("objectCore", shown ((Json.obj ·) <$> objectCore 0 obj)), ("anyCore", shown (anyCore 0)), ("any", shown Json.Parser.any)]

/-- The texts of up to `n` pieces that start with `s`. -/
partial def eachText (n : Nat) (s : String) (f : String → StateM σ Unit) : StateM σ Unit := do
  f s
  if n > 1 then for p in pieces do eachText (n - 1) (s ++ p) f

partial def eachPos (s : String) (p : s.Pos) (f : s.Pos → StateM σ Unit) : StateM σ Unit := do
  f p
  if h : ¬ p.IsAtEnd then eachPos s (p.next (by simpa using h)) f

def main : IO Unit := do
  for first in pieces do
    let hashes := Id.run do
      let ((), h) ← StateT.run (s := parsers.toArray.map fun _ => (7 : UInt64)) <| eachText 3 first fun s =>
        eachPos s s.startPos fun p => do
          let mut i := 0
          for (_, f) in parsers do
            let h := hash (f s p)
            modify fun a => a.modify i (mixHash · h)
            i := i + 1
      return h
    IO.println s!"{first.quote}: {hashes}"
  let mut h : UInt64 := 7
  for c in [0:0x3000] do
    let s := s!"a{Char.ofNat c}b{Char.ofNat (c * 7 % 0x110000)}"
    h := mixHash h (hash [s.quote, (Char.ofNat c).quote, Json.escape s "z", Json.renderString s "z", (Json.str s).compress, (Json.mkObj [(s, s)]).pretty])
  IO.println s!"written: {h}"
  for t in ["\"\\ud83d\\ude00\"", "{\"a\\n\":1,\"a\\n\":2}", "[1e3,1.50e1,-0,-0.0,1e-3,123456789012345678901234567890.5E+2]", "1e100000", "1e100001", "", "[", "{\"b\":[{}, [], {\"a\" : [ ] } ]}"] do
    match Json.parse t with
    | .ok j => IO.println s!"{t.quote}: {(j.compress.take 200)}"
    | .error e => IO.println s!"{t.quote}: {e}"
