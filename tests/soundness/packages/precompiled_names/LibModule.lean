module
/-! The same in a `module`, whose functions' bodies and helpers no other `module` sees. -/
@[noinline] def LibModule.helper (n : Nat) : String := if n = 0 then "zero" else "some"
@[noinline] public def LibModule.word (n : Nat) : String := LibModule.helper n
@[noinline] public def LibModule.twice (xs : List Nat) : List Nat := xs.map (fun x => x * 2)
