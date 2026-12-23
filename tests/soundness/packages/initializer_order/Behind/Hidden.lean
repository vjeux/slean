module

/-! A file reaches this module only through one that imports it privately. -/

public builtin_initialize hiddenCount : IO.Ref Nat ← IO.mkRef 1
initialize hiddenCount.modify (· + 1)
builtin_initialize hiddenCount.modify (· * 10)
public initialize hiddenTotal : Nat ← hiddenCount.get
