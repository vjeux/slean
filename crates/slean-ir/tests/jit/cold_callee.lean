/-!
`f` runs 64 times before it first calls `g`: with `SLEAN_JIT=1` and the default threshold, the
JIT compiles `f` alone (the interpreter never ran `g`), `f` then calls `g` through the
interpreter until `g` has run 64 times and is compiled in turn, and from then on `f` calls `g`'s
native code (`tests/compile_pile.rs`, `jit_compiles_hot_code_only`).
-/

@[noinline] def g (n : Nat) : Nat := n * 3 + 1

@[noinline] def f (n : Nat) : Nat := if n < 100 then n + 1 else g n

def main : IO Unit := do
  let mut s := 0
  for i in [0:300] do
    s := s + f i
  IO.println s
