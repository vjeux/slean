/-!
`exact? +all` and `apply? +all` list every proof that was found; one that can't be read back is said so in a message of its own, and the list goes on.
-/

set_option linter.unusedVariables false

-- Some of the proofs of `p` can't be read back as they're written (an implicit argument that isn't found again).
example (p : Prop) (h : p) : p := by exact? +all

example (p q : Prop) (h : p ∧ q) : q ∧ p := by apply? +all

-- None can: every proof is written as `⋯`. There's nothing to list, which is an error, and the only one.
inductive Two : Prop where
  | one
  | other

set_option pp.maxSteps 0 in
example : Two := by exact? +all

-- Without `+all` the one that can't be read back is the error itself.
set_option pp.maxSteps 0 in
example : Two := by exact?

-- `show_term` says it in a message, too, and the proof stands.
set_option pp.maxSteps 0 in
example : Two := by show_term exact Two.one
