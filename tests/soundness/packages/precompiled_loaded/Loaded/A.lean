/-! Each reference is for the checks of one file: a REPL runs them all in one process. -/
/-- The modules initialized so far, the last first. -/
initialize names : IO.Ref (List String) ← IO.mkRef ["A"]
/-- The first `n` of `names` when it is called. (Each use here asks for another number: the compiler makes
one constant of two calls that are the same.) -/
@[noinline] def namesNow (n : Nat) : List String := unsafe unsafeBaseIO (return (← names.get).take n)
/-- `names` as this module's constants are computed. -/
def namesAtA : List String := namesNow 11
@[noinline] def addName (name : String) : IO Unit := names.modify (name :: ·)
