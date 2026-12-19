import Lean
/-!
spec 040 FR63: `@[builtin_doc]` on a documented unnamed `builtin_initialize` declares its docstring
builtin as `initFn._regBuiltin…initFn.docString_1._@…`: `declName ++ `docString` is `Name.append`,
which keeps the hygienic initFn's macro scopes last (slean put the suffix after them, so its library
built from source lacked this declaration in 11 core modules, among them Lean.Meta.Tactic.Rfl).
A named one's builtins (`fooRef._regBuiltin.fooRef.docString_1`, `…declRange_3`) are unchanged.
-/
open Lean

/-- a documented unnamed initializer -/
@[builtin_doc]
builtin_initialize
  pure ()

/-- a documented named initializer -/
@[builtin_doc]
builtin_initialize fooRef : IO.Ref Nat ← IO.mkRef 0

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let mut names := #[]
  for (n, _) in (← getEnv).constants.map₂.toList do
    let s := toString n
    if (s.splitOn "_regBuiltin").length > 1 then
      names := names.push s
  for s in names.qsort (· < ·) do
    IO.println s
