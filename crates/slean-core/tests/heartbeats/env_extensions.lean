/-!
spec 017 FR4: inputs for `cargo xtask port-heartbeats`, which requires every command here to
charge the same heartbeats with each of slean's environment ports alone as with every port off.
Each command exercises the environment extensions: declarations (tags, maps, generation-tracked
writes), instances (a scoped extension), namespaces and `open` (scope activation), attributes.
-/

def phFirst : Nat := 1
def phSecond : Nat := 2
theorem phThm : phFirst = 1 := rfl
instance phInst : Inhabited Nat := ⟨3⟩
instance phInst2 : Inhabited Nat := ⟨4⟩

namespace PhNs
scoped instance phScoped : Inhabited Bool := ⟨true⟩
def phInner : Nat := 5
@[simp] theorem phSimp : phInner = 5 := rfl
end PhNs

open PhNs in
def phUsesScoped : Bool := default

section
open PhNs
def phOpened : Nat := phInner
end

structure PhPoint where
  x : Nat
  y : Nat
deriving Repr

@[reducible] def phAbbrev : Nat := 7
@[inline] def phInline (n : Nat) : Nat := n + 1
noncomputable def phNoncomp : Nat := Classical.choice ⟨0⟩
private def phPrivate : Nat := 8
protected def PhNs.phProtected : Nat := 9
mutual
def phEven : Nat → Bool
  | 0 => true
  | n + 1 => phOdd n
def phOdd : Nat → Bool
  | 0 => false
  | n + 1 => phEven n
end
