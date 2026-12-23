import Lean
import Std.Time
/-! What counts as white space: a space, a tab, a carriage return and a newline (`Char.isWhitespace`, `String.trimAscii`).
A form feed, a vertical tab and a no-break space don't: they stay in a token that a file declares, where it is read and where
it is printed, and at the ends of a text. -/
open Lean Elab Term

#eval (List.range 0x3100).filter fun n => (Char.ofNat n).isWhitespace
#eval (" \t\r\n\x0b\x0c\u00a0x\u00a0\x0c\x0b \t\r\n".trimAscii.copy.toList.map Char.toNat,
  "\x0c a ".trimAsciiStart.copy.toList.map Char.toNat, " a \x0c".trimAsciiEnd.copy.toList.map Char.toNat)
#eval (["a b", "a\x0cb", "a\u00a0b", "a\tb"].map fun s => (toString (some s)).toList.map Char.toNat)
#eval Std.Time.Database.TZdb.idFromPath "/usr/share/zoneinfo/ \x0cEurope /\tParis\x0c\n"

opaque f : Nat → Nat → Nat
opaque g : Nat → Nat
notation:65 l " \x0c⊹ " r => f l r
notation "\x0b§ " => g 1
notation "a\x0cb" => g 2
prefix:max "\u00a0ε" => g

/-- The term that `s` is, and as it is printed, each character that a text doesn't show by its number. -/
def reads (s : String) : TermElabM Unit := do
  let shown (s : String) := s.foldl (init := "") fun out c =>
    if 0x20 ≤ c.toNat && c.toNat < 0x7f || c.toNat > 0xff then out.push c else s!"{out}<{c.toNat}>"
  match Parser.runParserCategory (← getEnv) `term s with
  | .error e => logInfo m!"{shown s} is no term: {shown e}"
  | .ok stx =>
    let e ← instantiateMVars (← elabTerm stx none)
    let as := (← PrettyPrinter.ppTerm ⟨stx⟩).pretty
    logInfo m!"{shown s} is {shown (toString e)}, printed {shown as} and {shown (← Meta.ppExpr e).pretty}"

#eval reads "1 \x0c⊹ 2"
#eval reads "1\x0c⊹2"
#eval reads "1 ⊹ 2"
#eval reads "\x0b§"
#eval reads "§"
#eval reads "a\x0cb"
#eval reads "g a\x0cb"
#eval reads "\u00a0ε 3"
#eval reads "g \x0c 3"
#eval reads "g \u00a03"
