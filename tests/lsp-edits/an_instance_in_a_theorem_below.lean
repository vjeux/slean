import Lean
-- spec 043 FR6: the theorem below the edit has an instance in it that Lean had kept, and never looks at the type itself.
-- After the edit the instance is another, and the theorem is refused, as in stock Lean.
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

theorem says : Which.which T = "another type" := rfl
-- lsp-edits: next version
import Lean
-- spec 043 FR6: the theorem below the edit has an instance in it that Lean had kept, and never looks at the type itself.
-- After the edit the instance is another, and the theorem is refused, as in stock Lean.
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

theorem says : Which.which T = "another type" := rfl
-- lsp-edits: next version
import Lean
-- spec 043 FR6: the theorem below the edit has an instance in it that Lean had kept, and never looks at the type itself.
-- After the edit the instance is another, and the theorem is refused, as in stock Lean.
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

theorem says : Which.which T = "another type" := rfl
