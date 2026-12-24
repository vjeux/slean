import Lean
import Std.Time
/-!
spec 027 FR70: Meta's `inferType` cache compares two terms with a budget of 64 steps since v4.37.0 (`BudgetedCache`), and a part that is
one object in both costs nothing of it. Where the budget runs out the entry goes, the type is worked out again, and each variable that
is opened on the way takes a name. The numbers of the names after it stand in doc strings, and the order of a join point's parameters
in compiled code goes by them.

How many names have been taken after each command, as in official Lean:
- A nested inductive type: its `sizeOf_spec` theorems compare applications of a recursor that the engine makes as it unfolds. In Lean the
  recursor's parts are the environment's own, one object each, so the budget never runs out there.
- `by decide` with a date, and an `if h : …`: the type of one `fun` is asked for twice. Lean's cache loses the first answer in between.
-/
open Lean Elab Command
set_option Elab.async false
set_option linter.unusedVariables false
elab "names" : command => do logInfo m!"{(← get).ngen.idx}"

names
inductive Tree (α : Type) where
  | leaf (key : Nat) (val : α)
  | inner (key : Nat) (children : Array (Tree α))
  | node (key : Nat) (val : α) (children : Array (Tree α))
names

def first : Std.Time.PlainDate := ⟨1, 1, 1, by decide⟩
names

def escape (s : String) (force : Bool := false) : Option String :=
  if h : s.utf8ByteSize > 0 then
    if !force && s.any Char.isAlpha then some s else if s.any (· == '»') then none else some s
  else some s
names
