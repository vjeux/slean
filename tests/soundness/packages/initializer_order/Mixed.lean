import Turns
/-- Made by an `initialize`, for a `builtin_initialize`: 1, 10, 11. -/
initialize mixed : IO.Ref Nat ← IO.mkRef 1
builtin_initialize mixed.modify (· * 10)
initialize mixed.modify (· + 1)
/-- After the initializers of the module it imports: 20, 21, 42. -/
initialize turns.modify (· + 1)
builtin_initialize turns.modify (· * 2)
/-- Both kinds from one macro, in the order it makes them: 5, 6, 60, 61. -/
macro "both " r:ident : command => `(initialize ($r).modify (· + 1)
  builtin_initialize ($r).modify (· * 10)
  initialize ($r).modify (· + 1))
private initialize made : IO.Ref Nat ← IO.mkRef 5
both made
/-- Marked after they are defined, in the other order: 3, 4, 40. -/
initialize marked : IO.Ref Nat ← IO.mkRef 3
def markedFirst : IO Unit := marked.modify (· + 1)
def markedSecond : IO Unit := marked.modify (· * 10)
attribute [init] markedSecond
attribute [init] markedFirst
initialize all : List Nat ← return [← mixed.get, ← turns.get, ← made.get, ← marked.get]
