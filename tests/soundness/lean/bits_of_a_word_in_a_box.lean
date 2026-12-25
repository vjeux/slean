-- by-definition-before: 4.37.0 lean4#16205
/-! A `match` that takes the bits out of a word, where the word stands in a box. -/

def bitsOf : Option USize → Nat
  | some ⟨b⟩ => b.toNat
  | none => 0

def seven : USize := .ofNatLT 7 (Nat.lt_of_lt_of_le (by decide) USize.le_size)

theorem bitsOf_seven : bitsOf (some seven) = 7 := by decide
theorem bitsOf_seven' : bitsOf (some seven) = 7 := by native_decide

def bitsOfAll : List (Option USize × Option UInt64 × Option UInt32 × Option UInt16 × Option UInt8) → List Nat
  | (some ⟨a⟩, some ⟨b⟩, some ⟨c⟩, some ⟨d⟩, some ⟨e⟩) :: rest => a.toNat :: b.toNat :: c.toNat :: d.toNat :: e.toNat :: bitsOfAll rest
  | _ => []

@[noinline] def wordsOf (n : Nat) := (some n.toUSize, some n.toUInt64, some n.toUInt32, some n.toUInt16, some n.toUInt8)

#print axioms bitsOf_seven'

def main : IO Unit := do
  IO.println s!"{bitsOf (some seven)} {bitsOf none}"
  IO.println s!"{bitsOfAll [wordsOf 0, wordsOf 1, wordsOf 65537, wordsOf 4294967295]}"
#eval main
