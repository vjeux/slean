import Lean
/-!
spec 002 FR17, FR20: a tactic configuration with Occurrences fields, alone and in an `Option` and a
`List`, read by its `declare_config_elab` through Lean's own `EvalExpr Occurrences`. That instance
holds its `evalExpr` and its `expectedType?`, which `Option`'s and `List`'s instances read. The
values are constructors, terms to evaluate and whole-structure `config`s; `expectedType` and
`evalAs` take the instance as an object, as compiled code passes it.
-/
open Lean Meta Elab Tactic ConfigEval

deriving instance Repr for Occurrences

structure MyConfig where
  one : Occurrences := .all
  opt : Option Occurrences := none
  list : List Occurrences := []
  deriving Repr

declare_config_elab elabMyConfig MyConfig

elab "show_config" cfg:Parser.Tactic.optConfig : tactic => do
  logInfo m!"{repr (← elabMyConfig cfg)}"

def saved : MyConfig := { opt := some (.neg [2]), list := [.pos [1, 3]] }

example : True := by
  show_config
  show_config (one := .neg [2]) (opt := some (.pos [1, 3])) (list := [.pos [1, 3], .neg [2]])
  show_config (one := id (.neg [2])) (opt := id (some (.neg [2]))) (list := [id (.pos [1, 3]), .neg [2]])
  show_config (opt := some (id (.neg [2]))) (list := List.replicate 2 (.neg [2]))
  show_config (config := { one := .neg [2], opt := some (.neg [2]), list := [.neg [2], .pos [1, 3]] })
  show_config (config := { opt := none, list := [] })
  show_config (config := saved)
  show_config (config := { saved with one := .neg [2] })
  trivial

-- A value of another type, and one that evaluates to no constructor.
example : True := by
  show_config (opt := some 1)
  trivial

axiom unknown : Occurrences
example : True := by
  show_config (list := [unknown])
  trivial

@[noinline, nospecialize] def expectedType (α : Type) [EvalExpr α] : MessageData :=
  match EvalExpr.expectedType? α with
  | some t => m!"{t}"
  | none => "none"

@[noinline, nospecialize] def evalAs (α : Type) [EvalExpr α] [Repr α] (e : Expr) : MetaM Unit := do
  logInfo m!"{repr (← EvalExpr.evalExpr (α := α) e)}"

#eval show MetaM Unit from do
  logInfo m!"{expectedType Occurrences}, {expectedType (Option Occurrences)}, \
    {expectedType (List Occurrences)}"
#eval evalAs Occurrences (mkConst ``Occurrences.all)
#eval show MetaM Unit from do
  evalAs (Option Occurrences) (← mkAppM ``some #[mkConst ``Occurrences.all])
