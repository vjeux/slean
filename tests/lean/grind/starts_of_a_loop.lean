import Lean
/-!
spec 027 FR75: `grind` goes on from where the last one with the same hypotheses stood, within one loop over goals: `<;>`, `all_goals` and
`any_goals`. Each theorem here has such loops, one after the other or one in the other, or `grind`s that stand in none. What's printed is
how many names each took, and its proof. (slean-cli's `grind_starts` sees which of them slean takes over.)
-/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.proofs true

/-- How many names the command took, and what it says. -/
elab "asked " t:command : command => do
  let before := (← get).ngen.idx
  elabCommand t
  logInfo m!"{(← get).ngen.idx - before} names"
/-- `t`, with `Meta`'s and `Core`'s caches empty, as they are after a declaration was added: slean keeps a start only then. -/
elab "fresh " t:tactic : tactic => do
  modifyThe Meta.State ({ · with cache := {} })
  modifyThe Core.State ({ · with cache := {} })
  Tactic.evalTactic t

variable (a b c : Nat) (p q : Prop)

-- One after the other, in no loop.
asked theorem alone (h1 : a = b) (h2 : b = c) : a = c ∧ c = a := by
  constructor
  · fresh grind
  · fresh grind
#print alone
-- One goal alone is no loop, either.
asked theorem one (h1 : a = b) (h2 : b = c) : a = c := by
  all_goals fresh grind
#print one
asked theorem seqFocus (h1 : a = b) (h2 : b = c) (h3 : p) : a = c ∧ p ∧ c = a := by
  refine ⟨?_, ?_, ?_⟩ <;> fresh grind
#print seqFocus
asked theorem allGoals (h1 : a = b) (h2 : b = c) : a = c ∧ c = a := by
  constructor
  all_goals fresh grind
#print allGoals
asked theorem anyGoals (h1 : a = b) (h2 : b = c) : a = c ∧ c = a := by
  constructor
  any_goals fresh grind
#print anyGoals
asked theorem inOneAnother (h1 : a = b) (h2 : b = c) (h3 : p) : (a = c ∧ p) ∧ c = a ∧ b = a := by
  constructor <;> constructor <;> fresh grind
#print inOneAnother
asked theorem others (h1 : a = b) (h2 : b = c) : a = c ∧ (q → c = a) := by
  constructor
  all_goals (try intro h3); fresh grind
#print others
