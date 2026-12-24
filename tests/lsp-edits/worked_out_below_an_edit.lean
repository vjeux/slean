import Lean
-- spec 043 FR27: what Lean works out for a definition below the edit, it works out in the environment that the
-- definition was made in. That one has the edited proof as it is now, too.
open Lean Meta

structure Key where
  n : Nat
  deriving BEq, Hashable, TypeName
deriving instance TypeName for String

def proofOf (forConst of : Name) : MetaM String :=
  realizeValue forConst (Key.mk 0) do
    return toString (← ppExpr ((← getConstInfo of).value! (allowOpaque := true)))

theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact h.symm

def anchor : Nat := 0

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b
-- lsp-edits: next version, spliced
import Lean
-- spec 043 FR27: what Lean works out for a definition below the edit, it works out in the environment that the
-- definition was made in. That one has the edited proof as it is now, too.
open Lean Meta

structure Key where
  n : Nat
  deriving BEq, Hashable, TypeName
deriving instance TypeName for String

def proofOf (forConst of : Name) : MetaM String :=
  realizeValue forConst (Key.mk 0) do
    return toString (← ppExpr ((← getConstInfo of).value! (allowOpaque := true)))

theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact Eq.trans rfl h.symm

def anchor : Nat := 0

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b
-- lsp-edits: next version
import Lean
-- spec 043 FR27: what Lean works out for a definition below the edit, it works out in the environment that the
-- definition was made in. That one has the edited proof as it is now, too.
open Lean Meta

structure Key where
  n : Nat
  deriving BEq, Hashable, TypeName
deriving instance TypeName for String

def proofOf (forConst of : Name) : MetaM String :=
  realizeValue forConst (Key.mk 0) do
    return toString (← ppExpr ((← getConstInfo of).value! (allowOpaque := true)))

theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact Eq.trans rfl h.symm

def anchor : Nat := 0

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

run_meta logInfo (← proofOf ``anchor ``edited)
