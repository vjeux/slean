/-! Functions that take a closure: an object of who calls one with a known closure has a copy of it, and the copy calls what it calls. -/
@[noinline, nospecialize] def gcds (f : Nat → Nat) (a b : Nat) : Nat := f (Nat.gcd a b)
@[noinline, nospecialize] def products (f : Nat → Nat) (a b : Nat) : Nat := f (a * b)
@[noinline, nospecialize] def joined (f : Nat → Nat) (s t : String) (n : Nat) : String := if f n == 4 then s ++ t else s
@[noinline, nospecialize] def popped (f : Nat → Nat) (a : Array Nat) : Nat := f a.pop.size
@[noinline, nospecialize] def pushed (f : Nat → Nat) (s : String) : Nat := f (s.push 'x').length
@[noinline, nospecialize] def words (f : Nat → Nat) (n : Nat) : UInt64 := UInt64.ofNat (f n)
@[noinline, nospecialize] def less (f : Nat → Nat) (s t : String) : Nat := if s < t then f 1 else f 0
