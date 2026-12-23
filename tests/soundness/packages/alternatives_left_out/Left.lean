inductive T | a (n : Nat) | b (n : Nat) | c (n : Nat) deriving DecidableEq

@[noinline] opaque k : T := .c 1
def seven : IO T := return .a 7
attribute [init seven] k

/-- What Lean's compiler believes of `give`: a `T.b` or a `T.c`. -/
@[noinline] def give (n : Nat) : T := if n = 0 then k else .b n
@[noinline] def use (n : Nat) : Nat := match give n with | .a j => j | .b _ => 100 | .c _ => 200
@[noinline] def last (n acc : Nat) : Nat := let r := use n; if n = 0 then r else last (n - 1) (acc + r)
