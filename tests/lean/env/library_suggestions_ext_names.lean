import Lean
/-!
spec 002 FR24: the persistent extensions LibrarySuggestions registers keep Lean's names: a private
`builtin_initialize` of a `module` file (SineQuaNon's `triggerDenyListExt`) registers under its
`_private.<module>.0.` name.
-/
open Lean

#eval show IO Unit from do
  for e in (← persistentEnvExtensionsRef.get) do
    let n := e.name.toString
    if (n.splitOn "LibrarySuggestions").length > 1 then IO.println n
