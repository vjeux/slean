/-!
spec 023 FR93: a ported quotation match checks a node's kind, not its arity, as Lean's does
(Lean/Elab/Quotation.lean checks the arity of null nodes only). On the partial `conv` the
parser's error recovery leaves (`conv` with no `=>` and no conversion), Lean's `evalConv` runs
with `Syntax.missing` for the absent arguments, and the goal it leaves is reported as unsolved.
-/

def test2 : (Function.cderivingomp id id) = λ x : Nat => x := by
  conv inunction.comp _) =>
    trace_state
    simp (config := { unfoldPartialApp := true }) [Function.comp, id]
    trace_state
  rfl

example : 1 = 2 := by
  conv inunction.comp _) =>
  rfl
