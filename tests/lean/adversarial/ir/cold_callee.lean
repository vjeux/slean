/-!
`f` runs 64 times before it first calls `g` (ten calls with different arguments per iteration
of the loop, which itself gets hot only later): with a threshold of 64 runs
the JIT compiles `f` alone (the interpreter never ran `g`), `f` then calls `g` through the
interpreter until `g` has run 64 times and is compiled in turn, and from then on `f` calls `g`'s
native code (slean-ir's tests/hot_code.rs, `a_batch_has_only_what_ran`).
-/

@[noinline] def g (n : Nat) : Nat := n * 3 + 1

@[noinline] def f (n : Nat) : Nat := if n < 100 then n + 1 else g n

@[noinline] def tenTimes (i : Nat) : Nat :=
  f i + f (i + 1) + f (i + 2) + f (i + 3) + f (i + 4) + f (i + 5) + f (i + 6) + f (i + 7) +
    f (i + 8) + f (i + 9)

def main : IO Unit := do
  let mut s := 0
  for i in [0:300] do
    s := s + tenTimes i
  IO.println s

#eval main
