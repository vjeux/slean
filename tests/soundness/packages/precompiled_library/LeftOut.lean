/-! Lean's compiler takes a constant for what it was declared as, whatever its initializer sets it to, and leaves the
alternative for the other constructor out of a `match` on it. -/

inductive U where
  | a (n : Nat)
  | b (n m : Nat)
  | d

@[noinline] opaque k : U := .a 7
def three : IO U := return .b 3 6
attribute [init three] k

@[noinline] def give (n : Nat) : U := if n % 2 = 0 then k else .d
@[noinline] def use (n : Nat) : Nat := match give n with
  | .a j => j + n | .b j l => j * 10 + l + n | .d => 600 + n
