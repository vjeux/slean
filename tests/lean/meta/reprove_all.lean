import Lean
-- spec 001 FR2 (same declarations): `reprove`'s opaque definition carries `all := [name]`,
-- DefinitionVal's default (Lean/Declaration.lean:119), as Lean's reproveDecl builds it
-- (Lean/Util/Reprove.lean:41). The port left `all` empty.
theorem two : 1 + 1 = 2 := rfl

reprove two by decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for (n, ci) in env.constants.map₂.toList do
    if (`reprove_example).isPrefixOf n.eraseMacroScopes then
      if let .defnInfo v := ci then
        IO.println s!"{n.eraseMacroScopes}: all = {v.all.map (·.eraseMacroScopes)}"
