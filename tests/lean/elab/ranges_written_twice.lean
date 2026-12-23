import Lean
/-! spec 036 FR5: up to Lean v4.35.0 a declaration's ranges written again take the place of the first ones
(v4.36.0's `addDeclarationRanges` keeps the first): a declaration that fails leaves its ranges behind, and the
one that is right after it has its own. -/
open Lean Meta Elab Command

elab "ranges " n:ident : command => do
  let r ← findDeclarationRanges? n.getId
  logInfo m!"{n.getId}: {r.map fun r => (r.range.pos, r.range.endPos, r.selectionRange.pos, r.selectionRange.endPos)}"

/-- The first is no inductive type. -/
inductive I | mk (f : I → Nat)
inductive I
  | mk (n : Nat)
ranges I
ranges I.mk

structure S where
  x : Missing
/-- The structure that is right. -/
structure S where
  x : Nat
ranges S
ranges S.mk
ranges S.x

class C (α : Type) where
  y : Missing
class C (α : Type) where
  y :
    α
ranges C
ranges C.y

def f : Nat := "text"
/-- The definition that is right. -/
def f : Nat :=
  1
ranges f

theorem t : 1 = 2 := rfl
theorem t :
    1 = 1 := rfl
ranges t

instance i : Inhabited Missing := ⟨0⟩
@[instance] def i : Inhabited Nat :=
  ⟨0⟩
ranges i

initialize r : IO.Ref Missing ← IO.mkRef 0
initialize r : IO.Ref Nat ←
  IO.mkRef 0
ranges r

/-- One that fails after one that was right has the later ranges too. -/
def g : Nat := 1
def g : Nat :=
  2
ranges g
