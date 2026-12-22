/-!
spec 023 FR93: tactic quotation patterns on the partial nodes the parser's error recovery leaves,
matched as Lean matches them: the kind decides, and a null node's arity (an optional group's).
-/

-- `split` without its location argument: `split $t:term $[at $loc]?` matches, and the term is
-- refused.
example (n : Nat) : (match n with | 0 => 1 | _ => 1) = 1 := by
  split  simp [*]

-- `rintro` without its type ascription argument: the pattern matches, and the goals it leaves are
-- reported.
example (p q : Prop) : p ∨ q → q ∨ p := by
  rintro (h | h   · exact Or.inr h

-- `grind`'s `[params]` group without its `]`: the pattern fails.
example (a : Nat) (h : 0 < a) : 0 < a := by
  grind [Nat.lt_irrefl /- unterminated
