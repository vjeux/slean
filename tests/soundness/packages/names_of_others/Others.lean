@[noinline] def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + 2
@[noinline] def small (n : Nat) : Nat := deep n + 1
@[noinline, nospecialize] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f (deep n))
/-! Small ones: a caller in another module can have their code in the place of the call, and what that calls its own code doesn't name. -/
@[noinline] def sine (x : Float) : Float := Float.sin x * x
@[noinline] def failed (s : String) : String := toString (IO.userError s)
@[noinline] def squares (n s : Nat) : Nat := match n with
  | 0 => s
  | n + 1 => squares n (s + n * n + if s % 7 == 3 then 11 else if s % 5 == 2 then s + n else if s % 3 == 1 then n * 13 + 17 else 0)
@[noinline] def squared (n : Nat) : Nat := squares n n + 1
