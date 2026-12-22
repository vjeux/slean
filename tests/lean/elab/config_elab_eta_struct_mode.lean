import Lean
/-!
spec 002 FR17, FR20: a tactic configuration with EtaStructMode fields, alone and in an `Option` and
a `List`, read by its `declare_config_elab` through Lean's own `EvalExpr EtaStructMode`. That
instance holds its `evalExpr` and its `expectedType?`, which `Option`'s and `List`'s instances read.
The values are constructors, terms to evaluate and whole-structure `config`s; `expectedType` and
`evalAs` take the instance as an object, as compiled code passes it.
-/
open Lean Meta Elab Tactic ConfigEval

structure MyConfig where
  one : EtaStructMode := .all
  opt : Option EtaStructMode := none
  list : List EtaStructMode := []
  deriving Repr

declare_config_elab elabMyConfig MyConfig

elab "show_config" cfg:Parser.Tactic.optConfig : tactic => do
  logInfo m!"{repr (← elabMyConfig cfg)}"

def saved : MyConfig := { opt := some .none, list := [.notClasses] }

example : True := by
  show_config
  show_config (one := .none) (opt := some .notClasses) (list := [.notClasses, .none])
  show_config (one := id .none) (opt := id (some .none)) (list := [id .notClasses, .none])
  show_config (opt := some (id .none)) (list := List.replicate 2 .none)
  show_config (config := { one := .none, opt := some .none, list := [.none, .notClasses] })
  show_config (config := { opt := none, list := [] })
  show_config (config := saved)
  show_config (config := { saved with one := .none })
  trivial

-- A value of another type, and one that evaluates to no constructor.
example : True := by
  show_config (opt := some 1)
  trivial

axiom unknown : EtaStructMode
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
  logInfo m!"{expectedType EtaStructMode}, {expectedType (Option EtaStructMode)}, \
    {expectedType (List EtaStructMode)}"
#eval evalAs EtaStructMode (mkConst ``EtaStructMode.notClasses)
#eval show MetaM Unit from do
  evalAs (Option EtaStructMode) (← mkAppM ``some #[mkConst ``EtaStructMode.notClasses])
