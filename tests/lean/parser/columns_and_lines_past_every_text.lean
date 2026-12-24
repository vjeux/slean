/-
`checkColEqFn`, `checkColGeFn`, `checkColGtFn` and `checkLineEqFn` compare two lines or columns as numbers, however
large they are: a proof can ask about a position past every text (spec 002 FR35).
-/
module
import Lean
import all Lean.Parser.Basic
import all Lean.Parser.Types
import all Lean.Data.Position
import all Lean.Environment
open Lean Parser

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }

/-- One line that begins at 0, so that a column is the distance from there. -/
def map : FileMap := { source := "", positions := #[⟨0⟩] }

def goes (check : String → ParserFn) (saved : Option Nat) (pos : Nat) (m := map) : Bool :=
  let c : ParserContext :=
    { inputString := "", fileName := "", fileMap := m, endPos := ⟨0⟩, endPos_valid := by decide
      env := .ofKernelEnv environment, options := {}, prec := 0, tokens := {}, savedPos? := saved.map (⟨·⟩) }
  (check "x" c { stxStack := .empty, pos := ⟨pos⟩, cache := { tokenCache := {}, parserCache := {} } }).errorMsg.isNone

def checks : List (String × (String → ParserFn)) :=
  [("colEq", checkColEqFn), ("colGe", checkColGeFn), ("colGt", checkColGtFn), ("lineEq", checkLineEqFn)]

/-- What each check says of two places one apart, equal, and the other way round, by the function. -/
def around (n : Nat) : List (String × List Bool) :=
  checks.map fun (name, check) => (name, [(n, n + 1), (n, n), (n + 1, n), (n, 0), (0, n)].map fun (a, b) => goes check a b)

/-- The same by what the definitions say of the numbers. -/
def expected (n : Nat) : List (String × List Bool) :=
  let places := [(n, n + 1), (n, n), (n + 1, n), (n, 0), (0, n)]
  [("colEq", places.map fun (a, b) => b == a), ("colGe", places.map fun (a, b) => b ≥ a),
   ("colGt", places.map fun (a, b) => b > a), ("lineEq", places.map fun _ => true)]

#eval around 5
#eval around (2 ^ 64)
#eval [2 ^ 31, 2 ^ 32, 2 ^ 63 - 2, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 65, 2 ^ 200].map fun n =>
  around n == expected n
#eval checks.map fun (name, check) => (name, goes check none (2 ^ 64))
