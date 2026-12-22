/-! The same in a shared library. -/

initialize countLinked : IO.Ref Nat ← IO.mkRef 1
builtin_initialize countLinked.modify (· * 10)
initialize countLinked.modify (· + 1)
initialize totalLinked : Nat ← countLinked.get
