import Lean
/-!
spec 002 FR17, FR20: a user's tactic whose configuration has an `Option TransparencyMode`, given as
a whole-structure `config`. Its `EvalExpr (Option TransparencyMode)` reads the `expectedType?` of
Lean's `EvalExpr TransparencyMode`, which slean's instance lacked: `lean` died without a message.
-/
open Lean Meta Elab Tactic

structure MyConfig where
  mode : Option TransparencyMode := none

declare_config_elab elabMyConfig MyConfig

elab "my_tac" cfg:Parser.Tactic.optConfig : tactic => do
  let c ← elabMyConfig cfg
  logInfo m!"{c.mode == some .reducible}"

example : True := by
  my_tac (config := { mode := some .reducible })
  trivial
