import Lean
import Std.Tactic.Do

/-!
spec 023 FR94: the keyed tables of parenthesizers, formatters, macros, elaborators and unexpanders
hold Lean's entries under Lean's keys, in the order a lookup tries them. A parser's printers are
keyed by the node it builds: `tacticSeqIndentGt`'s are `tacticSeq`'s first, `antiquotNestedExpr`'s
are under the kind of that name.
-/

open Lean Elab PrettyPrinter

#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.constants.map₁.toList.map (·.1) ++ Parser.getSyntaxNodeKinds env
  let keys := (names.toArray.qsort Name.lt).toList.eraseReps
  let table {γ} (what : String) (attr : KeyedDeclsAttribute γ) := do
    for key in keys do
      let entries := attr.getEntries env key
      unless entries.isEmpty do
        IO.println s!"{what} {key}: {entries.map (·.declName)}"
  table "parenthesizer" parenthesizerAttribute
  table "formatter" formatterAttribute
  table "category parenthesizer" categoryParenthesizerAttribute
  table "macro" macroAttribute
  table "tactic" Tactic.tacticElabAttribute
  table "term" Term.termElabAttribute
  table "command" Command.commandElabAttribute
  table "delab" Delaborator.delabAttribute
  table "unexpander" Delaborator.appUnexpanderAttribute
  table "grind tactic" Tactic.Grind.grindTacElabAttribute

/-- A partial `case` in a `tacticSeq`: `tacticSeqIndentGt`'s last alternative prints nothing. -/
def partialSeq : Syntax :=
  let node (kind : SyntaxNodeKind) (args : Array Syntax) := Syntax.node .none kind args
  node ``Parser.Tactic.tacticSeq #[node ``Parser.Tactic.tacticSeq1Indented
    #[mkNullNode #[node ``Parser.Tactic.case #[.atom .none "case"]]]]

#eval show CoreM Unit from do
  IO.println s!"[{← ppTerm ⟨partialSeq⟩}]"
