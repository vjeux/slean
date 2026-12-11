import Lean
open Lean Elab Tactic

/-!
spec 001 FR1: `declare_config_elab_legacy` elaborators run Lean.Elab.Tactic.Config's `elabConfig`:
field paths through a parent structure, `+opt`/`-opt`, a repeated field, two `config :=` sources,
an unknown and a non-Boolean option (recovered), a `by` value (its `Unhygienic.run` quotation shown
in the type error) and a type error, with the reference's messages and values.
-/

structure MyBase where
  c : Nat := 3
deriving Repr

structure MyCfg extends MyBase where
  a : Nat := 1
  b : Bool := false
deriving Repr

set_option linter.deprecated false in
declare_config_elab_legacy elabMyCfg MyCfg

syntax (name := myTac) "my_tac" Lean.Parser.Tactic.optConfig : tactic

@[tactic myTac] def evalMyTac : Tactic := fun stx => do
  let cfg ← elabMyCfg stx[1]
  logInfo m!"{repr cfg}"

example : True := by my_tac; trivial
example : True := by my_tac (a := 5) +b; trivial
example : True := by my_tac (config := { a := 7 }) -b (c := 9); trivial
example : True := by my_tac (a := 2) (a := 4); trivial
example : True := by my_tac (d := 2); trivial
example : True := by my_tac +a; trivial
example : True := by my_tac (config := { c := 2 }) (config := { a := 1 }); trivial
example : True := by my_tac (toMyBase.c := 8); trivial
example : True := by my_tac (a := by exact 3); trivial
example : True := by my_tac (a := "x") (b := true); trivial
