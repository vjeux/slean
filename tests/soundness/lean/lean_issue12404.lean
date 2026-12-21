-- Lean v4.36.0 tests/elab/issue12404.lean: mutual well-founded defs generate Opaque `_unsafe_rec`
-- heads whose arguments must be compared before unfolding (stock Lean compares !is_abbrev).
def foo (pat : ByteArray) (stackPos : Nat) (hst : stackPos < pat.size) : { n : Nat // n ≤ stackPos } :=
  if h : stackPos = 0 then
    ⟨0, by simp⟩
  else
    go (stackPos - 1) (by omega)
termination_by stackPos
where
  go (guess : Nat) (hg : guess < stackPos) : { n : Nat // n ≤ stackPos } :=
    if pat[guess] = pat[stackPos] then
      ⟨guess + 1, by omega⟩
    else if h : guess = 0 then
      ⟨0, by simp⟩
    else
      have : (foo pat (guess - 1) (by omega)) < guess := by
        have := (foo pat (guess - 1) (by omega)).property
        omega
      go (foo pat (guess - 1) (by omega)) (by omega)
  termination_by guess
