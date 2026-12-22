
def fib (n : Nat) :=
  match n with
  | 0 | 1 => 1
  | x+2 => fib x + fib (x+1)
termination_by structural n

set_option diagnostics true in
set_option diagnostics.threshold 10 in
theorem fib_20 : fib 20 = 10946 := rfl

def fib' : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => fib' n + fib' (n + 1)

set_option diagnostics true in
set_option diagnostics.threshold 10 in
example : fib' 15 = 987 ∧ fib' 15 = 987 := ⟨rfl, rfl⟩
