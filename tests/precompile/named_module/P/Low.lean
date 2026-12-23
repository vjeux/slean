initialize depth : IO.Ref Nat ← IO.mkRef 0
@[noinline] def down (n : Nat) : IO Nat := do depth.modify (· + n); depth.get
