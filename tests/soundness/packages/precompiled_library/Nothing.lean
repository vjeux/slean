/-- `Void`, which Lean 4.37.0 calls `ST.Internal.Void`: it holds nothing at run time. -/
abbrev Hollow : Type := by first | exact Void Unit | exact ST.Internal.Void Unit
def hollow : Hollow := by first | exact Void.mk () | exact ST.Internal.Void.mk ()

/-- `T.a` is a scalar, of a type that Lean's compiler calls `obj`. -/
inductive T where
  | a (x : Hollow)
  | b (n : Nat)
/-- It is only lent here: Lean's own compiled code ends where it counts one. -/
structure Holds where
  t : T
  n : Nat

@[noinline] def Holds.isB (h : @& Holds) : Bool := match h.t with | .b _ => true | _ => false
def first (k : Nat) : Bool := (Holds.mk (if k == 0 then .a hollow else .b k) k).isB
