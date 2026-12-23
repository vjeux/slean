/-!
Many tasks run the same mutually recursive functions at once, so that with a low threshold their
batches are compiled, published and compiled again by the two-tier JIT while other threads call
them through their entry slots (slean-ir's tests/hot_code.rs, `threads_call_a_batch_while_it_is_compiled_again`).
-/

mutual
@[noinline] def evenSum : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => oddSum n (acc + n % 3)
@[noinline] def oddSum : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => evenSum n (acc + n % 5)
end

@[noinline] def work (seed : Nat) : Nat :=
  (List.range 40).foldl (fun acc i => acc + evenSum (100 + (seed + i) % 7) 0) 0

def main : IO Unit := do
  let tasks := (List.range 48).map fun i => Task.spawn fun _ => work i
  let total := tasks.foldl (fun acc t => acc + t.get) 0
  IO.println total

#eval main
