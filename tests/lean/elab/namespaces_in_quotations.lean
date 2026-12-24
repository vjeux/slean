module
import all Lean.Elab.ConfigEval.DeriveEvalExpr
import all Lean.Elab.ConfigEval.DeriveEvalTerm
public meta import Lean
public import Lean
/-!
spec 023 FR93: a parenthesis that a quotation makes carries the namespaces that are open where the quotation is written. The two files
of `Lean.Elab.ConfigEval` that derive an evaluator for a type open `Lean.Internal.ErrorUtils` since Lean 4.37.0. Every such list in
the commands that they elaborate.
-/
open Lean Elab Command

/-- The lists of open namespaces in a syntax, each once. -/
meta partial def opens : Syntax → List String
  | .ident _ _ n pre =>
    if n.eraseMacroScopes.isAnonymous then [s!"{pre.map fun | .namespace n => n | .decl n _ => n}"] else []
  | .node _ _ as => (as.toList.flatMap opens).eraseDups
  | _ => []

public structure Point where
  x : Nat
  y : Bool
public inductive Color | red | green (n : Nat)

/-- What a command elaborates, by the info trees that it leaves. -/
meta def made (x : CommandElabM Unit) : CommandElabM (List String) := do
  let old := (← get).infoState
  modify fun s => { s with infoState := { enabled := true } }
  try x catch e => logInfo e.toMessageData
  let trees := (← get).infoState.trees
  modify fun s => { s with infoState := old }
  return (trees.toList.flatMap fun t => t.foldInfo (init := []) fun _ i l => match i with
    | .ofCommandInfo i => l ++ opens i.stx
    | .ofTermInfo i => l ++ opens i.stx
    | .ofMacroExpansionInfo i => l ++ opens i.output
    | _ => l).eraseDups

run_cmd
  let kind ← `(Parser.Term.attrKind|)
  let ref ← getRef
  for t in [``Point, ``Color] do
    let type := mkConst t
    IO.println s!"a term of {t}: {← made (ConfigEval.ensureEvalTerm none kind ref ref type)}"
    IO.println s!"an expression of {t}: {← made (ConfigEval.ensureEvalExpr none kind ref ref type)}"
    IO.println s!"the same by `MetaEval`: {← made (ConfigEval.deriveEvalExprUsingMetaEval none kind ref ref type)}"
