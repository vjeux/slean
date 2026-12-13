/-!
Spec 001 FR1: a file with `\r\n` line endings whose Verso docstrings hold code elements: the main
input is normalized (`crlfToLf`) and the code elements then reuse the normalized source's map.
Error positions must stay the reference's. Output compared to the reference Lean's.
-/
set_option doc.verso true

/-- A wrong element {lean}`Nat.succ "x"` after {lean}`Nat.zero`. -/
def b : Nat := 2

/-- Unknown {lean}`doesNotExist`. -/
def d : Nat := 4
