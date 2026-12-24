import Std.Time
import Lean
open Lean Meta Elab
/-! spec 002 FR36: `parseSigned`, `parseNatToBounded` and `exactlyChars.go` (all private) are given a parser. What it answers goes on as
it is: the input that it leaves may be of another text than the one it was given, or at a place that no text has, and an error may
have one too. -/
elab "private% " n:ident : term => do mkConstWithFreshMVarLevels (mkPrivateNameCore `Std.Time.Format.Basic n.getId)

abbrev Input := (s : String) × s.Pos
abbrev Parser := Std.Internal.Parsec.String.Parser

def shows [ToString α] : Std.Internal.Parsec.ParseResult α Input → String
  | .success ⟨s, p⟩ a => s!"{repr s} at {p.offset.byteIdx}: {a}"
  | .error ⟨s, p⟩ e => s!"{repr s} at {p.offset.byteIdx}: error: {e}"

/-- What a parser may leave of its input. -/
unsafe def leaves : List (String × (Input → Input)) :=
  [("as it came", id),
   ("one on", fun ⟨s, p⟩ => if h : p ≠ s.endPos then ⟨s, p.next h⟩ else ⟨s, p⟩),
   ("the end", fun ⟨s, _⟩ => ⟨s, s.endPos⟩),
   ("another text, its start", fun _ => ⟨"other", "other".startPos⟩),
   ("another text, its end", fun _ => ⟨"another text", "another text".endPos⟩),
   ("the text and more", fun ⟨s, p⟩ => ⟨s ++ "-", ⟨p.offset, lcProof⟩⟩),
   ("past the end", fun ⟨s, _⟩ => ⟨s, ⟨⟨s.utf8ByteSize + 7⟩, lcProof⟩⟩),
   ("past every text", fun ⟨s, p⟩ => ⟨s, ⟨⟨p.offset.byteIdx + 2 ^ 64⟩, lcProof⟩⟩)]

/-- Parsers that say `a`, or fail in two ways. -/
def parsers (leave : Input → Input) (a : α) : List (Parser α) :=
  [fun it => .success (leave it) a, fun it => .error (leave it) .eof, fun it => .error (leave it) (.other "no")]

/-- A function of parsers, held by an instance: it runs itself, whatever Lean's compiler makes of a call. -/
class Runs (α β : Type) where
  run : Parser α → Parser β
abbrev Three := Std.Time.Internal.Bounded.LE 3 9
instance : Runs Nat Int := ⟨private% Std.Time.parseSigned⟩
instance : Runs Nat Three := ⟨fun p => (private% Std.Time.parseNatToBounded) (n := 3) (m := 9) p⟩
instance : Runs Char String := ⟨fun p => (private% Std.Time.exactlyChars.go) p 3 "a" 1⟩
@[noinline] def through [r : Runs α β] : Parser α → Parser β := r.run

def inputs : List Input :=
  ["", "-", "-7", "7-", "é-é", "--"].flatMap fun s => [⟨s, s.startPos⟩, ⟨s, s.startPos.nextn 1⟩, ⟨s, s.endPos⟩]
unsafe def all (what : String) [Runs α β] (value : β → Format) (values : List α) (itself : Parser α → Parser β) : IO Unit := do
  for it in inputs do
    for (how, leave) in leaves do
      for a in values do
        for p in parsers leave a do
          let asked := (match · with | Std.Internal.Parsec.ParseResult.success it b => shows (.success it (value b).pretty) | .error it e => shows (α := Nat) (.error it e))
          let (x, y) := (asked (itself p it), asked (through (β := β) p it))
          IO.println s!"{what}, {how}, {repr it.1} at {it.2.offset.byteIdx}: {x}{if x == y then "" else s!" AND {y}"}"

#eval all "parseSigned" (format ·) [0, 5, 2 ^ 64] (private% Std.Time.parseSigned)
#eval all "parseNatToBounded" (β := Three) (format ·.val) [2, 3, 9, 10, 2 ^ 64] (fun p => (private% Std.Time.parseNatToBounded) (n := 3) (m := 9) p)
#eval all "exactlyChars.go" (fun s => repr s) ['x', '-', 'é'] (fun p => (private% Std.Time.exactlyChars.go) p 3 "a" 1)

/-! A parser that answers otherwise each time, from what it's given: every step goes on where the one before ended. -/
def grows : Parser Char := fun ⟨s, p⟩ =>
  let t := s ++ toString s.length ++ "-"
  if s.length < 40 then .success ⟨t, t.endPos⟩ (Char.ofNat ('a'.toNat + s.length % 26)) else .error ⟨t, t.startPos⟩ (.other s!"at {p.offset.byteIdx}")
#eval ([0, 1, 5, 12, 40].map fun n => shows ((private% Std.Time.exactlyChars.go) grows n "" 0 ⟨"-", "-".startPos⟩)).forM IO.println
#eval ([0, 1, 5, 12, 40].map fun n => shows ((private% Std.Time.exactlyChars) grows n ⟨"-", "-".startPos⟩)).forM IO.println
/-! The number of a sign's parser: Lean's `-` of any number. -/
#eval ([0, 1, 2 ^ 62, 2 ^ 63, 2 ^ 64, 10 ^ 30].map fun n => shows ((private% Std.Time.parseSigned) (pure n) ⟨"-", "-".startPos⟩)).forM IO.println
/-! What runs a parser says where it failed. -/
def elsewhere : Parser Nat := fun _ => .error ⟨"another text", "another text".endPos⟩ .eof
#eval IO.println (repr (elsewhere.run "x"))
unsafe def nowhere (n : Nat) : Parser Nat := fun ⟨s, _⟩ => .error ⟨s, ⟨⟨n⟩, lcProof⟩⟩ (.other "no")
#eval ([7, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 30].map fun n => repr ((nowhere n).run "x")).forM IO.println
