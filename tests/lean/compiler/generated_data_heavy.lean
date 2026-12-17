/-!
spec 023 FR72: a pass's scope sets are not copied per binder. `def table` below compiles to a
chain of about 16,000 `let`s (plus 12,000 closed terms after `extractClosed`): with a copy of
the in-scope set per binder (pullInstances, the LCNF checker) and an inferBorrow parameter map
copied per update, slean took 11.8 s and 4.8 GB on it (the reference 3.9 s, 0.7 GB), and a
10,000-entry table 120 s and 28 GB. lean-bench `core/generated-data-heavy` times the same shape.
-/
set_option maxRecDepth 100000

open Lean in
/-- `big_table% n`: the list literal `[(0, "s0"), (1, "s1"), …]` of `n` pairs. -/
macro "big_table%" n:num : term => do
  let entries ← (List.range n.getNat).toArray.mapM fun i =>
    `(($(quote i), $(quote s!"s{i}")))
  `([$entries,*])

def table : List (Nat × String) := big_table% 4000

#eval table.length
#eval table.getLast?
