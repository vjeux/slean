/-!
`loop` is called once and runs 10,000 iterations, which count as runs: with `SLEAN_JIT=1` the JIT
compiles it while it runs, and the iterations left run in its native code
(`tests/compile_pile.rs`, `jit_compiles_hot_loops`).
-/

@[noinline] def loop : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => loop i (acc + (i + 1) % 7)

def main : IO Unit :=
  IO.println (loop 10000 0)
