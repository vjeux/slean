module
public initialize marks : IO.Ref (List String) ← IO.mkRef ["A"]
@[noinline] public def marksNow (n : Nat) : List String := unsafe unsafeBaseIO (return (← marks.get).take n)
public def marksAtA : List String := marksNow 31
