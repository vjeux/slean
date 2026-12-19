/-!
Spec 001 FR1: Verso docstring code elements are elaborated over input contexts of the whole file's
source; slean-parser's `mkInputContext` reuses the source's `FileMap` across them (and skips the
`crlfToLf` rebuild when there is no `\r\n`). The positions of errors inside code elements, after
several earlier elements, must stay the reference's. Output compared to the reference Lean's.
-/
set_option doc.verso true

/-- The successor {lean}`Nat.succ 1` and {lean}`(2 : Nat) + 1`. -/
def a : Nat := 1

/-- A wrong element {lean}`Nat.succ "x"` after a good one {lean}`Nat.zero`. -/
def b : Nat := 2

/--
Two lines,
with {lean}`List.map (· + 1) [1, 2]` and a wrong {lean}`(1 : String)` on the second one.
-/
def c : Nat := 3

/-- Unknown {lean}`doesNotExist` and a role argument {lean (name := x)}`fun x : Nat => x`. -/
def d : Nat := 4
