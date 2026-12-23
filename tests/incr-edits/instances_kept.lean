import Lean
-- spec 043 FR6: the edited command makes two types and asks for an instance of each, and Lean keeps the answers in the
-- environment. The definition below has the instance of the new text, in the messages and in the `.olean`.
open Lean Meta

class Which (α : Type) where
  which : String

instance (priority := low) other (α : Type) : Which α := ⟨"another type"⟩
instance nat : Which Nat := ⟨"Nat"⟩

def ofType (n : Name) : Expr := mkApp (mkConst ``Which) (mkConst n)

macro "two% " t:term:max u:term:max : command => `(
  @[reducible] def $(mkIdent `T) : Type := $t
  @[reducible] def $(mkIdent `U) : Type := $u
  run_meta do discard <| synthInstance (ofType `T); discard <| synthInstance (ofType `U))

two% Bool Nat

theorem unrelated : 1 + 1 = 2 := rfl

def ofT : String := Which.which T
#eval ofT
-- incr-edits: next version (declined)
import Lean
-- spec 043 FR6: the edited command makes two types and asks for an instance of each, and Lean keeps the answers in the
-- environment. The definition below has the instance of the new text, in the messages and in the `.olean`.
open Lean Meta

class Which (α : Type) where
  which : String

instance (priority := low) other (α : Type) : Which α := ⟨"another type"⟩
instance nat : Which Nat := ⟨"Nat"⟩

def ofType (n : Name) : Expr := mkApp (mkConst ``Which) (mkConst n)

macro "two% " t:term:max u:term:max : command => `(
  @[reducible] def $(mkIdent `T) : Type := $t
  @[reducible] def $(mkIdent `U) : Type := $u
  run_meta do discard <| synthInstance (ofType `T); discard <| synthInstance (ofType `U))

two% Nat Bool

theorem unrelated : 1 + 1 = 2 := rfl

def ofT : String := Which.which T
#eval ofT
