/-!
`loop` is called once and runs 10,000 iterations, which count as runs: the JIT compiles it while it
runs, and the iterations left run in its native code (slean-ir's tests/hot_code.rs,
`a_loop_is_compiled_while_it_runs`).
-/

@[noinline] def loop : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => loop i (acc + (i + 1) % 7)

def main : IO Unit :=
  IO.println (loop 10000 0)

#eval main
