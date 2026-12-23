import Lean
-- spec 043 FR6: the edited command makes two types and asks for an instance of each, and Lean keeps the answers for the
-- commands below. After the edit the types have changed places, and what's below has the other instances, as in stock
-- Lean.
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

-- which one it is, without another look at the type
run_meta logInfo (if (← synthInstance (ofType `T)).isConstOf ``nat then "nat" else "another")

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

run_meta logInfo m!"T: {← synthInstance (ofType `T)}, U: {← synthInstance (ofType `U)}"

theorem inAStatement : Which.which T = Which.which T := rfl
set_option pp.explicit true in
#print inAStatement

def ofT : String := Which.which T
#eval (ofT, Which.which U)
theorem says : ofT = "another type" := rfl
#print axioms says
-- lsp-edits: next version
import Lean
-- spec 043 FR6: the edited command makes two types and asks for an instance of each, and Lean keeps the answers for the
-- commands below. After the edit the types have changed places, and what's below has the other instances, as in stock
-- Lean.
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

-- which one it is, without another look at the type
run_meta logInfo (if (← synthInstance (ofType `T)).isConstOf ``nat then "nat" else "another")

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

run_meta logInfo m!"T: {← synthInstance (ofType `T)}, U: {← synthInstance (ofType `U)}"

theorem inAStatement : Which.which T = Which.which T := rfl
set_option pp.explicit true in
#print inAStatement

def ofT : String := Which.which T
#eval (ofT, Which.which U)
theorem says : ofT = "another type" := rfl
#print axioms says
-- lsp-edits: next version
import Lean
-- spec 043 FR6: the edited command makes two types and asks for an instance of each, and Lean keeps the answers for the
-- commands below. After the edit the types have changed places, and what's below has the other instances, as in stock
-- Lean.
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

-- which one it is, without another look at the type
run_meta logInfo (if (← synthInstance (ofType `T)).isConstOf ``nat then "nat" else "another")

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

run_meta logInfo m!"T: {← synthInstance (ofType `T)}, U: {← synthInstance (ofType `U)}"

theorem inAStatement : Which.which T = Which.which T := rfl
set_option pp.explicit true in
#print inAStatement

def ofT : String := Which.which T
#eval (ofT, Which.which U)
theorem says : ofT = "another type" := rfl
#print axioms says
