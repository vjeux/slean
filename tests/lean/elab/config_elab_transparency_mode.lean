import Lean
/-!
spec 002 FR17, FR20: a tactic configuration with TransparencyMode fields, alone and in an `Option`
and a `List`, read by its `declare_config_elab` through Lean's own `EvalExpr TransparencyMode`. That
instance holds its `evalExpr` and its `expectedType?`, which `Option`'s and `List`'s instances read.
The values are constructors, terms to evaluate and whole-structure `config`s; `expectedType` and
`evalAs` take the instance as an object, as compiled code passes it.
-/
open Lean Meta Elab Tactic ConfigEval

structure MyConfig where
  one : TransparencyMode := .default
  opt : Option TransparencyMode := none
  list : List TransparencyMode := []
  deriving Repr

declare_config_elab elabMyConfig MyConfig

elab "show_config" cfg:Parser.Tactic.optConfig : tactic => do
  logInfo m!"{repr (← elabMyConfig cfg)}"

def saved : MyConfig := { opt := some .reducible, list := [.instances] }

example : True := by
  show_config
  show_config (one := .reducible) (opt := some .instances) (list := [.instances, .reducible])
  show_config (one := id .reducible) (opt := id (some .reducible)) (list := [id .instances, .reducible])
  show_config (opt := some (id .reducible)) (list := List.replicate 2 .reducible)
  show_config (config := { one := .reducible, opt := some .reducible, list := [.reducible, .instances] })
  show_config (config := { opt := none, list := [] })
  show_config (config := saved)
  show_config (config := { saved with one := .reducible })
  trivial

-- A value of another type, and one that evaluates to no constructor.
example : True := by
  show_config (opt := some 1)
  trivial

axiom unknown : TransparencyMode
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
  logInfo m!"{expectedType TransparencyMode}, {expectedType (Option TransparencyMode)}, \
    {expectedType (List TransparencyMode)}"
#eval evalAs TransparencyMode (mkConst ``TransparencyMode.all)
#eval show MetaM Unit from do
  evalAs (Option TransparencyMode) (← mkAppM ``some #[mkConst ``TransparencyMode.all])
