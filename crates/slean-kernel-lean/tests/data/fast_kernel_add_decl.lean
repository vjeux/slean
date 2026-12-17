-- Declarations the elaborator hands to the kernel (`addDecl`), some it must accept and some it
-- must reject, for the fast kernel's check on `addDecl` (spec 014 FR15).
import Lean
open Lean Elab Command

def fkDouble (n : Nat) : Nat := n + n
theorem fkDouble_two : fkDouble 2 = 4 := rfl
inductive FkTree where
  | leaf
  | node (l r : FkTree)
def FkTree.size : FkTree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1
example : (FkTree.node .leaf .leaf).size = 3 := rfl
structure FkPair where
  fst : Nat
  snd : Bool
theorem fkPair_eta (p : FkPair) : p = ⟨p.fst, p.snd⟩ := rfl
-- Unnamed constructor arguments: hygienic binder names, whose induction hypotheses the
-- generated recursor names before the macro scopes.
inductive FkList where
  | nil
  | cons : Nat → FkList → FkList
def FkList.len : FkList → Nat
  | .nil => 0
  | .cons _ t => t.len + 1
example : (FkList.cons 1 .nil).len = 1 := rfl

/-- Adds `d` (the kernel reports a rejection as an error). -/
def fkAdd (d : Declaration) : CommandElabM Unit :=
  liftCoreM <| addDecl d

def fkNat (n : Nat) : Expr := mkRawNatLit n
def fkEq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) a b
def fkRefl (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) a

-- A theorem whose proof proves something else.
#eval fkAdd <| .thmDecl
  { name := `fkBadThm, levelParams := [], type := fkEq (fkNat 1) (fkNat 2), value := fkRefl (fkNat 1) }
-- A theorem the kernel proves by evaluation.
#eval fkAdd <| .thmDecl
  { name := `fkGoodThm, levelParams := [], type := fkEq (mkApp (mkConst ``fkDouble) (fkNat 21)) (fkNat 42),
    value := fkRefl (fkNat 42) }
-- A definition whose value does not have its type.
#eval fkAdd <| .defnDecl
  { name := `fkBadDef, levelParams := [], type := mkConst ``Bool, value := fkNat 3,
    hints := .abbrev, safety := .safe }
-- A name the environment already has.
#eval fkAdd <| .defnDecl
  { name := ``fkDouble, levelParams := [], type := mkConst ``Nat, value := fkNat 3,
    hints := .abbrev, safety := .safe }
-- An unknown constant.
#eval fkAdd <| .axiomDecl
  { name := `fkUnknown, levelParams := [], type := mkConst `fkNoSuchConstant, isUnsafe := false }
