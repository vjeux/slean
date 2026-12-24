module
public import Of.Slow
import Of.Theorem
/-! Whoever imports this module has no `deep` by it, and the compiled bodies name `deep`. -/
@[expose] public def viaSlow (n : Nat) : Nat := slow n
@[expose] public def twice (f : Nat → Nat) (n : Nat) : Nat := f (slow (f n))
@[expose] public def loops (n : Nat) (s : Nat) : Nat := match n with
  | 0 => s
  | n + 1 => loops n ((slow s) % 7)
