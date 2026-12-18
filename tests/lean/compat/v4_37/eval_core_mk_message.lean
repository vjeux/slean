import Lean

/-!
spec 036 FR5: `Lean.Elab.Command.elabEvalCore` at Lean v4.37.0 (Lean/Elab/BuiltinEvalCommand.lean)
takes the `mkMessage : Expr → MetaM Expr` that renders the value, and `silenceUnit`. The message
must be a `MessageData` (a type mismatch otherwise), a `Unit` action shows its value when
`silenceUnit` is unset, and `throwUnsupportedSyntax` from `mkMessage` hands the command to the
next elaborator.
-/

open Lean Elab Command Meta

/-- The value's `toString`, as a message. -/
def showMessage (e : Expr) : MetaM Expr := do
  mkAppM ``MessageData.ofFormat #[← mkAppM ``Std.Format.text #[← mkAppM ``toString #[e]]]

syntax (name := evalShow) "#eval_show " term : command
syntax (name := evalShowAll) "#eval_show_all " term : command
syntax (name := evalRaw) "#eval_raw " term : command
syntax (name := evalMaybe) "#eval_maybe " term : command

@[command_elab evalShow] def elabEvalShow : CommandElab
  | `(#eval_show%$tk $t) => elabEvalCore false tk t none showMessage
  | _ => throwUnsupportedSyntax

@[command_elab evalShowAll] def elabEvalShowAll : CommandElab
  | `(#eval_show_all%$tk $t) => elabEvalCore false tk t none showMessage (silenceUnit := false)
  | _ => throwUnsupportedSyntax

/-- `mkMessage` returns the value itself, which is not a `MessageData`. -/
@[command_elab evalRaw] def elabEvalRaw : CommandElab
  | `(#eval_raw%$tk $t) => elabEvalCore false tk t none pure
  | _ => throwUnsupportedSyntax

/-- Tried after `elabEvalMaybe`, declared later. -/
@[command_elab evalMaybe] def elabEvalMaybeFallback : CommandElab := fun _ =>
  logInfo "the next elaborator"

@[command_elab evalMaybe] def elabEvalMaybe : CommandElab
  | `(#eval_maybe%$tk $t) => elabEvalCore false tk t none fun _ => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

#eval_show (1 + 2 : Nat)
#eval_show "a" ++ "b"
#eval_show (pure 7 : IO Nat)
-- A `Unit` action: nothing to show, unless `silenceUnit` is unset.
#eval_show (pure () : IO Unit)
#eval_show_all (pure () : IO Unit)
#eval_show_all (IO.println "out" : IO Unit)
#eval_raw (1 : Nat)
#eval_maybe (5 : Nat)
-- The builtin commands pass the module's own `mkMessageData`.
#eval (2 : Nat) + 2
run_meta logInfo "run_meta"
