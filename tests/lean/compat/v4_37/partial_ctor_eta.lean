/-!
spec 036 FR3: Lean v4.37.0 (tests/elab/12520_1.lean, GitHub #22): partially-applied structure
constructors must be eta-expanded during definitional equality in both Meta (`isDefEqEtaStruct`)
and the kernel (`try_eta_struct_core` / `eta_struct`).
-/

structure T where
  val : Bool
  proof : True

variable (x : True → T)

example : (T.mk (x True.intro).val) = x := rfl
example : x = (T.mk (x True.intro).val) := rfl

structure Pair (α : Type) where
  fst : α
  snd : True

example (p : True → Pair Nat) : Pair.mk (p True.intro).fst = p := rfl
example (p : True → Pair Nat) : p = Pair.mk (p True.intro).fst := rfl

structure Box where
  val : Bool

/--
error: Type mismatch
  rfl
has type
  ?m.3 = ?m.3
but is expected to have type
  f = Box.mk
-/
#guard_msgs in
example (f : Bool → Box) : f = Box.mk := rfl
