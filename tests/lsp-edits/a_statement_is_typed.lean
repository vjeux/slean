-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
-- lsp-edits: next version
-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo (a b

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
-- lsp-edits: next version
-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo (a b : Nat × Nat) (h : a.1 =

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
-- lsp-edits: next version
-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo (a b : Nat × Nat) (h : a.1 = b.1)

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
-- lsp-edits: next version
-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo (a b : Nat × Nat) (h : a.1 = b.1) (k : a.2 = b.2) :

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
-- lsp-edits: next version
-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo (a b : Nat × Nat) (h : a.1 = b.1) (k : a.2 = b.2) : a = b := by
  exact Prod.

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
-- lsp-edits: next version
-- spec 023 FR121: a theorem with an attribute that asks for the whole theorem is typed, letter by letter, above a command. Each version
-- is done, whatever is there of the statement yet. (Until Dec 25, 2026 the file stood still at the first of them, for good.)
@[ext] theorem foo (a b : Nat × Nat) (h : a.1 = b.1) (k : a.2 = b.2) : a = b := by
  exact Prod.ext h k

example (a b : Nat) : a + b = b + a := by
  omega

example : 1 = 2 := by decide
