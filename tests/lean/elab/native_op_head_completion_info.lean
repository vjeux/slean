import Lean
open Lean Elab Command

/-! spec 027 FR28: an operator tree resolves its head (`toTree`'s `resolveId? f`, `resolveName`'s
`CompletionInfo.id`) before its operands, first in the tree's node: `Eq✝` for `binrel%`,
`HAdd.hAdd✝` for `binop%`. The native elaborator's trees made no such node. -/

def foo (n : Nat) : Nat := n + 1

elab "#completions " : command => do
  let src := "theorem baz (m : Nat) : foo m = m + 1 := by\n  show m + 1 = m + 1\n  rfl"
  let .ok stx := Parser.runParserCategory (← getEnv) `command src | throwError "parse"
  elabCommand stx
  let trees := (← getInfoState).trees
  let some t := trees.toList.find? (fun _ => true) | logInfo "no trees"
  let ids := t.foldInfo (init := #[]) fun _ i acc =>
    match i with
    | .ofCompletionInfo (.id _ id ..) => acc.push id
    | _ => acc
  logInfo m!"{ids.toList}"

#completions
