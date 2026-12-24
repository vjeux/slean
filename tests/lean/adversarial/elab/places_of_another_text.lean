/- aé→𝔸 é→𝔸a →𝔸aé 𝔸aé→ aé→𝔸 é→𝔸a →𝔸aé 𝔸aé→ aé→𝔸 é→𝔸a →𝔸aé 𝔸aé→
     é→𝔸a →𝔸aé 𝔸aé→ aé→𝔸 é→𝔸a →𝔸aé 𝔸aé→ aé→𝔸 é→𝔸a →𝔸aé 𝔸aé→ -/
import Lean
/-!
spec 002 FR46: a metaprogram can elaborate a command that it has parsed from a text of its own. The places in that command's syntax
are places in that text, while Lean's elaborators look them up in this file, where one may be inside a character: the comment
above has characters of one to four bytes. Lean goes on from such a place, and so does slean.
-/
open Lean Elab Command

def parse (s : String) : CommandElabM Syntax := do
  let .ok stx := Parser.runParserCategory (← getEnv) `command s | throwError "no command: {s}"
  return stx

/-- Eight places at the file's start, and one past its end. -/
def places : List Nat := List.range 8 ++ [100000]

/-- `s`, elaborated at each of the places. -/
elab "at_each_place " s:str : command => do
  for k in places do
    logInfo m!"from {k}"
    elabCommand (← parse ("".pushn ' ' k ++ s.getString))

structure Pair where (x : Nat) (y : Nat)

-- a suggestion asks for the indentation of the line it's on
at_each_place "example (x : Nat) : x + 0 = x := by simp?"
at_each_place "example (x : Nat) : x + 0 = x := by exact?"
at_each_place "example (x : Nat) : x + 0 = x := by show_term simp"
at_each_place "example (x : Nat) : x + 0 = x := by grind?"
at_each_place "example : Pair := {}"
at_each_place "example : Pair := { x := 1 }"
at_each_place "example (x : Nat) : Nat := let y := x; 3"

/-- A declaration with a doc comment, at each of the places, and how the comment was read: its parser asks whether it's at the
start of a block. What's printed on the way isn't compared. -/
elab "documented_at_each_place " n:ident s:str : command => do
  for k in places do
    let stx ← parse ("".pushn ' ' k ++ "set_option doc.verso true in /-- " ++ s.getString ++ s!" -/ def {n.getId}{k} := 1")
    discard <| IO.FS.withIsolatedStreams (elabCommand stx)
    let read ← findDocString? (← getEnv) (Name.mkSimple s!"{n.getId}{k}")
    logInfo m!"from {k}: {repr read}"

documented_at_each_place text "some {name}`Nat` text"
documented_at_each_place title "# Title\n\n * one\n * two {lean}`1 + 1`\n"
documented_at_each_place link "{nope}[x] *b* _c"
documented_at_each_place code "```lean\n#check 1\n```"
