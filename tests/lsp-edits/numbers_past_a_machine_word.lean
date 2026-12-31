-- spec 043 FR41: a type that says a number from 2^64 on, and one over a definition that unfolds to another type now. What the kernel makes of either is known again.
def Over (α : Type) : Type := α
theorem between : 1 = 1 := rfl
inductive Big : Nat → Type where
  | one : Big 340282366920938463463374607431768211456
  | more (n : Nat) (h : n < 340282366920938463463374607431768211456) : Big n → Big (n + 1)
inductive Tree where
  | leaf : Tree
  | node : List Tree → Array Tree → Tree
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
def Over (α : Type) : Type := Option α
theorem between : 1 = 1 := rfl
inductive Big : Nat → Type where
  | one : Big 340282366920938463463374607431768211456
  | more (n : Nat) (h : n < 340282366920938463463374607431768211456) : Big n → Big (n + 1)
inductive Tree where
  | leaf : Tree
  | node : List Tree → Array Tree → Tree
theorem below : 2 = 2 := rfl
