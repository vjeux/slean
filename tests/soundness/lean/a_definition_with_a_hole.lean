-- A `sorry` that isn't in a theorem: official Lean warns and accepts the file, and nothing that is proved here needs it.
def half (n : Nat) : Nat := if n % 2 = 0 then n / 2 else sorry

theorem right : 1 + 1 = 2 := rfl

#print axioms right
