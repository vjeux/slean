-- spec 043 FR24: a message whose text Lean puts together of several pieces (`m!"… {x} …"`) has the same pieces here: a panel gets each by itself.
import Lean
example : Nat := let _x := _; 0
example : Nat := have _x : _ := _; 0
example : Nat := let _x : Sort _ := PUnit; 0
example : Nat := have _x : Sort _ := PUnit; 0
mutual
  def even : Nat → Bool
    | 0 => true
    | n + 1 => odd n
  termination_by n => n
  def odd : Nat → Bool
    | 0 => false
    | n + 1 => even n
end
mutual
  def one : Nat → Bool
    | 0 => true
    | n + 1 => two n
  termination_by n => n
  def two : Nat → Bool
    | 0 => false
    | n + 1 => three n
  def three : Nat → Bool
    | 0 => false
    | n + 1 => one n
end
namespace A def g (n : Nat) (h : n = 0) : Nat := n + h.elim end A
namespace B def g (n : Nat) (h : n = 1) : Nat := n + nowhere end B
open A B in
example : Nat := g
  (n := true) ("a" + 1)
open Nowhere
namespace C.D end C.D
namespace E.D end E.D
open C E in open D
set_option trace.Elab.lint true in
example : 1 = 1 := rfl
-- lsp-edits: next version
-- spec 043 FR24: a message whose text Lean puts together of several pieces (`m!"… {x} …"`) has the same pieces here: a panel gets each by itself.
import Lean
example : Nat := let _x := _; 0
example : Nat := have _x : _ := _; 0
example : Nat := let _x : Sort _ := PUnit; 0
example : Nat := have _x : Sort _ := PUnit; 0
mutual
  def even : Nat → Bool
    | 0 => true
    | n + 1 => odd n
  termination_by n => n
  def odd : Nat → Bool
    | 0 => false
    | n + 1 => even n
end
mutual
  def one : Nat → Bool
    | 0 => true
    | n + 1 => two n
  termination_by n => n
  def two : Nat → Bool
    | 0 => false
    | n + 1 => three n
  def three : Nat → Bool
    | 0 => false
    | n + 1 => one n
end
namespace A def g (n : Nat) (h : n = 0) : Nat := n + h.elim end A
namespace B def g (n : Nat) (h : n = 1) : Nat := n + nowhere end B
open A B in
example : Nat := g
  (n := true) ("a" + 1)
open Nowhere
namespace C.D end C.D
namespace E.D end E.D
open C E in open D
set_option trace.Elab.lint true in
example : 2 = 2 := rfl
