import Lean
/-!
spec 023 FR109: a trailing parser takes what stands before it off the parser's stack. A program can run one on a stack with
nothing on it, where stock Lean's says "index out of bounds" or takes `Syntax.missing`, and goes on.
-/
open Lean Parser
/-- A trailing parser run by itself on a stack a program made: with something on it, as the parser leaves it, or with nothing. -/
def go (n : String) (p : Parser) (text : String) (stk : List Syntax) : CoreM Unit := do
  let env ← getEnv
  let mut st := mkParserState text
  for x in stk do st := st.pushSyntax x
  let s := p.fn.run (mkInputContext text "<input>") { env, options := {} } (getTokenTable env) st
  IO.println s!"{n} {text} on {stk.length}: {s.stxStack.toSubarray.toArray} {s.errorMsg.map toString}"
#eval show CoreM Unit from do
  for stk in [[], [mkIdent `x], [mkIdent `x, mkIdent `y]] do
    for (n, p, t) in ([("proj", Term.proj, ".a"), ("proj", Term.proj, " a"), ("arrow", Term.arrow, "→ Nat"), ("arrow", Term.arrow, "x"), ("addLit", Level.addLit, "+ 1"), ("subst", Term.subst, "▸ h"), ("pipeProj", Term.pipeProj, "|>.a"), ("explicitUniv", Term.explicitUniv, ".{u}")] : List (String × TrailingParser × String)) do go n p t (stk.map (·.raw))
