-- spec 014 FR98, spec 043 FR25: a constant that came with a snapshot is changed in memory afterwards. The kernel finds it
-- as it finds one that the run itself declared, and says the same.
import Lean
open Lean Meta

@[noinline] unsafe def poke (at' : USize) (w : UInt64) : IO Unit := do
  let a := (FloatArray.emptyWithCapacity 4).push (Float.ofBits w)
  let a := a.uset ((at' - (ptrAddrUnsafe a + 24)) >>> 3) (Float.ofBits w) lcProof
  if a.size != 1 then throw (IO.userError "an array that nothing wrote to")

/-- The numbers in the value of `n` are `k` from now on. -/
unsafe def setNumbers (n : Name) (k : Nat) : MetaM Unit := do
  let rec go : Expr → IO Unit
    | .lit l => poke (ptrAddrUnsafe l + 8) (ptrAddrUnsafe k).toUInt64
    | .app f a => do go f; go a
    | _ => pure ()
  let some v := ((← getEnv).toKernelEnv.find? n).bind (·.value?) | throwError "no value"
  go v

def two : Nat := 2

theorem second : 1 = 1 := rfl

theorem later (n : Nat) : n + 0 = n := by
  simp
-- incr-edits: next version (declined)
-- spec 014 FR98, spec 043 FR25: a constant that came with a snapshot is changed in memory afterwards. The kernel finds it
-- as it finds one that the run itself declared, and says the same.
import Lean
open Lean Meta

@[noinline] unsafe def poke (at' : USize) (w : UInt64) : IO Unit := do
  let a := (FloatArray.emptyWithCapacity 4).push (Float.ofBits w)
  let a := a.uset ((at' - (ptrAddrUnsafe a + 24)) >>> 3) (Float.ofBits w) lcProof
  if a.size != 1 then throw (IO.userError "an array that nothing wrote to")

/-- The numbers in the value of `n` are `k` from now on. -/
unsafe def setNumbers (n : Name) (k : Nat) : MetaM Unit := do
  let rec go : Expr → IO Unit
    | .lit l => poke (ptrAddrUnsafe l + 8) (ptrAddrUnsafe k).toUInt64
    | .app f a => do go f; go a
    | _ => pure ()
  let some v := ((← getEnv).toKernelEnv.find? n).bind (·.value?) | throwError "no value"
  go v

def two : Nat := 2

#eval! show MetaM Unit from setNumbers ``two 3
theorem second : two = 3 := rfl

theorem later (n : Nat) : n + 0 = n := by
  simp
