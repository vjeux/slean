import Lean
/-!
spec 002 FR17, FR20: a tactic configuration with ApplyNewGoals fields, alone and in an `Option` and
a `List`, read by its `declare_config_elab` through Lean's own `EvalExpr ApplyNewGoals`. That
instance holds its `evalExpr` and its `expectedType?`, which `Option`'s and `List`'s instances read.
The values are constructors, terms to evaluate and whole-structure `config`s; `expectedType` and
`evalAs` take the instance as an object, as compiled code passes it.
-/
open Lean Meta Elab Tactic ConfigEval

deriving instance Repr for ApplyNewGoals

structure MyConfig where
  one : ApplyNewGoals := .nonDependentFirst
  opt : Option ApplyNewGoals := none
  list : List ApplyNewGoals := []
  deriving Repr

declare_config_elab elabMyConfig MyConfig

elab "show_config" cfg:Parser.Tactic.optConfig : tactic => do
  logInfo m!"{repr (← elabMyConfig cfg)}"

def saved : MyConfig := { opt := some .all, list := [.nonDependentOnly] }

example : True := by
  show_config
  show_config (one := .all) (opt := some .nonDependentOnly) (list := [.nonDependentOnly, .all])
  show_config (one := id .all) (opt := id (some .all)) (list := [id .nonDependentOnly, .all])
  show_config (opt := some (id .all)) (list := List.replicate 2 .all)
  show_config (config := { one := .all, opt := some .all, list := [.all, .nonDependentOnly] })
  show_config (config := { opt := none, list := [] })
  show_config (config := saved)
  show_config (config := { saved with one := .all })
  trivial

-- A value of another type, and one that evaluates to no constructor.
example : True := by
  show_config (opt := some 1)
  trivial

axiom unknown : ApplyNewGoals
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
  logInfo m!"{expectedType ApplyNewGoals}, {expectedType (Option ApplyNewGoals)}, \
    {expectedType (List ApplyNewGoals)}"
#eval evalAs ApplyNewGoals (mkConst ``ApplyNewGoals.all)
#eval show MetaM Unit from do
  evalAs (Option ApplyNewGoals) (← mkAppM ``some #[mkConst ``ApplyNewGoals.all])
