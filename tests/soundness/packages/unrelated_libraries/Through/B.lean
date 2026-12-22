module
public import Through.A
@[inline, expose] public def inl (n : Nat) : Nat := g n
@[specialize, expose] public def spec (f : Nat → Nat) (n : Nat) : Nat := f (g n)
