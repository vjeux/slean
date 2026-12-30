import Lean
-- (memory_declaration.lean) A reference that is read at another type.
structure Ref (α : Type) where
  ref : IO.Ref α
def other (r : IO.Ref Nat) : IO.Ref (Nat × Nat) := { ref := r.ref, h := ⟨(0, 0)⟩ }
#eval show IO Unit from do
  let r ← IO.mkRef 123456789
  let p ← (other r).get
  IO.println p.1
theorem after : 1 = 1 := rfl
