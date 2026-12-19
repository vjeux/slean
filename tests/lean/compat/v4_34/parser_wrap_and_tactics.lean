/-!
spec 036 FR5 Layer 2 (v4.34): exercises `CacheableParserContext.forbiddenTks` (`Array String`,
upgraded from `Option String` in v4.34), `withAntiquotFn` (`isCatAntiquot : Bool`, still v4.34),
`wrapInstance` (`exposeAux : Bool`, added in v4.34), and `TerminationHints` (6 fields).
-/
inductive Tree34 (α : Type) where
  | leaf : α → Tree34 α
  | node : Tree34 α → Tree34 α → Tree34 α
deriving Repr

def ack34 : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack34 m 1
  | m + 1, n + 1 => ack34 m (ack34 (m + 1) n)
termination_by m n => (m, n)

#eval ack34 2 3

def sumDo34 (xs : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return acc

#eval sumDo34 [1, 2, 3, 4]

theorem omega_grind_34 (a b c : Int) (h1 : a = b) (h2 : b = c) : a + 2 = c + 2 := by
  grind

#print Nat.rec
