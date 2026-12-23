/-! A reference that one check changes: no other reads it. -/
initialize kept : IO.Ref (List String) ← IO.mkRef ["Kept"]
@[noinline] def keptNow (n : Nat) : List String := unsafe unsafeBaseIO (return (← kept.get).take n)
def keptAtLoad : List String := keptNow 11
