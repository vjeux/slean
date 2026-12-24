module
public import A
public meta import A
public import B
public meta import B

/-! `Low1` and `Low2` declare the same names, and this file its own: `A` runs `Low1`'s, `B` runs `Low2`'s, and what the
file declares is the file's. -/

meta def helper (n : Nat) : Nat := n + 30
meta def unboxed (n : UInt64) : UInt64 := n + 30
meta def word (n : Nat) : String := if n % 2 == 0 then "even30" else "odd 30."

meta def is [BEq α] [ToString α] (x y : α) : IO Unit := unless x == y do throw (.userError s!"{x}, not {y}")

#eval is (A.numbers 1) [11, 11, 12, 12, 13, 10]
#eval is (B.numbers 1) [21, 21, 22, 22, 23, 20]
#eval is (A.lists 1) [[12, 13], [10, 11, 12]]
#eval is (B.lists 1) [[22, 23], [20, 21, 22]]
#eval is (A.strings 1) ["odd 10.", "even10", "1 10 1"]
#eval is (B.strings 1) ["odd 20.", "even20", "1 20 1"]
#eval is ((A.funs ()).map (· 5)) [15, 20, 16, 15, 18]
#eval is ((B.funs ()).map (· 5)) [25, 30, 26, 25, 28]
#eval is ((A.funsOfWords ()).map (· 5)) [15, 16]
#eval is ((B.funsOfWords ()).map (· 5)) [25, 26]
#eval is (helper 1, unboxed 1, word 1, [unboxed].map (· 5)) (31, 31, "odd 30.", [35])

-- (often enough to be compiled)
#eval is (A.loop 30000) 430
#eval is (B.loop 30000) 75
example : (A.loop 30000, B.loop 30000) = (430, 75) := by native_decide
example : True := by
  fail_if_success have wrong : A.loop 30000 = B.loop 30000 := by native_decide
  trivial

-- (each has its own reference, and each initializer has run once)
#eval do is (← A.count 1) 12
#eval do is (← B.count 1) 22
#eval do is (← A.count 100) 112
#eval do is (← B.count 100) 122
