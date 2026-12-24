-- by-definition-before: 4.34.0 (stock Lean v4.33.1 computes the whole string too)
-- #52, the reporter's file: the text from byte 1 of "a" to byte 2^64 - 1 is "", as `decide` proves; slean for Lean 4.33.1 computed "a".
/-! `String.Pos.Raw.extract` with an end past 2^63 returns the whole string, whatever the start is. -/

/-- The text of `s` between the bytes `i` and `j`. -/
@[noinline] def cut (s : String) (i j : Nat) : String := String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩

/-- `true` by `ok_eq`: "a" has nothing after its first byte. The compiled `extract` returns "a". -/
def ok : Bool := cut "a" 1 18446744073709551615 == ""
theorem ok_eq : ok = true := by decide
#print axioms ok_eq
#eval cut "a" 1 18446744073709551615
#eval cut "a" 1 100
#eval ok
