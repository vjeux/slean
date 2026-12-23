/-! Both kinds in turn: `total` is 11 in the order of the commands. -/

initialize count : IO.Ref Nat ← IO.mkRef 1
builtin_initialize count.modify (· * 10)
initialize count.modify (· + 1)
initialize total : Nat ← count.get

/-! An attribute given later, in the other order: that of the definitions counts, and `after` is 20. -/

initialize later : IO.Ref Nat ← IO.mkRef 1
def addOne : IO Unit := later.modify (· + 1)
def timesTen : IO Unit := later.modify (· * 10)
attribute [init] timesTen
attribute [init] addOne
initialize after : Nat ← later.get
