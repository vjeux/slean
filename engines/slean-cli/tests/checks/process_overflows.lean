import Lean
partial def deep (n : Nat) : Nat := 1 + deep (n + 1)
#eval deep 0
