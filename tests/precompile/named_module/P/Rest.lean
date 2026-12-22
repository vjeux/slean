import P.Low
initialize rest : IO.Ref Nat ← do IO.mkRef ((← down 100) + 1)
@[noinline] def restDown : IO (List Nat) := return [← rest.get, ← down 10]
