-- by-definition: stock Lean's answer isn't asked
/-!
Constants of one block that need each other through its functions. Each has a value, by its definition and by the theorems. A program
computes them as it starts, one after the other, and one that's read before that is a variable that nobody has set.
-/

-- `c2` needs `c1`, which needs `c0`.
mutual
def c0 : Option Nat := g 0
partial_fixpoint
def c1 : Option Nat := g 1
partial_fixpoint
def c2 : Option Nat := g 2
partial_fixpoint
@[noinline] def g (n : Nat) : Option Nat :=
  if n = 0 then some 7 else if n = 1 then do return (← c0) + 1 else if n = 2 then do return (← c1) + 1 else c2
partial_fixpoint
end
theorem c0_eq : c0 = some 7 := by rw [c0, g]; simp
theorem c1_eq : c1 = some 8 := by rw [c1, g]; simp [c0_eq]
theorem c2_eq : c2 = some 9 := by rw [c2, g]; simp [c1_eq]

-- The same the other way round, and with numbers of a byte: a variable that nobody has set is a number, too.
mutual
unsafe def b2 : UInt8 := h 2
unsafe def b1 : UInt8 := h 1
unsafe def b0 : UInt8 := h 0
@[noinline] unsafe def h (n : Nat) : UInt8 := if n = 2 then b1 + 1 else if n = 1 then b0 + 1 else if n = 0 then 7 else b2
end
unsafe def bytesByThem (_ : Unit) : List UInt8 := [b0, b1, b2, h 5]
@[implemented_by bytesByThem] opaque bytes (_ : Unit) : List UInt8

/-- One that needs itself only behind a test that fails, and one that's handed on. -/
def first : Option Nat := if (10 : Nat) > 5 then some 3 else first
partial_fixpoint
unsafe def handed : Array Nat := #[1, 2, last (fun n => handed[n]!) 0]
where @[noinline] last (f : Nat → Nat) (n : Nat) : Nat := if n > 5 then f n else n + 3
unsafe def handedByIt (_ : Unit) : Array Nat := handed
@[implemented_by handedByIt] opaque array (_ : Unit) : Array Nat

def main : IO Unit := do
  IO.println s!"{c0} {c1} {c2} {g 5}"
  IO.println s!"{bytes ()} {first} {array ()}"
#eval main
