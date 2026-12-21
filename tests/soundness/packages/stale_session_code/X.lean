import M
@[noinline] def h (n acc : Nat) : Nat := match n with
  | 0 => acc
  | k + 1 => h k (g acc)
