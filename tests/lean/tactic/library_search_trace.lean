/-! `exact?`'s `Tactic.librarySearch` trace: the top node classifies `librarySearch`'s `Option`
result as Lean's `ExceptToTraceResult ε (Option α)` does, so a closed goal (`none`) prints ❌, and
each candidate's node prints ✅ or 💥. -/

-- spec 023 FR49: traces print as Lean's; a node's emoji follows its result type's ExceptToTraceResult instance.

set_option trace.Tactic.librarySearch true in
example (P : Prop) (h : P) : P := by exact?

set_option trace.Tactic.librarySearch true in
example (P Q : Prop) (h : P → Q) (p : P) : Q := by exact?
