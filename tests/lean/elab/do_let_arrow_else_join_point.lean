/-! spec 001 FR1 and FR2: `let pat ← rhs | alt` in a `do` block elaborates its continuation
through `elabDoIdDecl`'s default `.nonDuplicable` kind (Lean/Elab/BuiltinDo/Let.lean:278), so an
`if` or `match` on the right-hand side shares the rest of the block through a `__do_jp` join point
instead of a copy in each branch. slean passed the enclosing continuation's kind, which is
duplicable at the end of a block, and copied it (corpus: dxogrp/morew,
Morew.Elab.DCP.Registry's `let some expression ← if … then … else … | return false`). -/
set_option pp.sanitizeNames false

def viaIf (xs : Array Nat) (i : Nat) : IO Bool := do
  let some e ←
      if i > 3 then pure (some i) else pure xs[i]?
    | return false
  IO.println s!"{e}"
  return e > 2

def viaMatch (o : Option Nat) (xs : Array Nat) : IO Nat := do
  let some e ← match o with
      | some k => pure xs[k]?
      | none => pure (some 0)
    | return 7
  IO.println s!"{e}"
  return e + 1

def inLoop (xs : Array (Option Nat)) : IO Nat := do
  let mut s := 0
  for x in xs do
    let some n ← if s > 10 then pure none else pure x | continue
    s := s + n
  return s

def plainArrow (o : IO (Option Nat)) : IO Nat := do
  let some e ← o | return 0
  return e

#print viaIf
#print viaMatch
#print inLoop
#print plainArrow
#eval viaIf #[1, 2, 5] 2
#eval viaMatch (some 1) #[4, 9]
#eval inLoop #[some 3, none, some 4, some 20, some 1]
