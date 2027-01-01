@[noinline] def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + 2
@[noinline] def small (n : Nat) : Nat := deep n + 1
@[noinline, nospecialize] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f (deep n))
