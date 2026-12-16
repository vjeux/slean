/-!
spec 036 FR3: before Lean v4.36.0, pattern-variable collection keeps a `choice` node that has a
`structInst` alternative as a `choice` node of that one alternative (v4.36.0 resolves the node to
the alternative and records a `ChoiceResolutionInfo`).
-/

structure P where
  a : Nat
  b : Nat

-- `{x, y}` also parses as a structure instance with field abbreviations: a `choice` node.
syntax (name := pairNotation) "{" term ", " term "}" : term
macro_rules (kind := pairNotation) | `({ $x, $y }) => `(($x, $y))

def sum : P → Nat
  | {a, b} => a + b

#eval sum ⟨1, 2⟩

def swap : P → P
  | {a, b} => {a := b, b := a}

#eval (swap ⟨3, 4⟩).a
