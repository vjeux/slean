import Lean
/-! One evaluation asks for Lean's own code (`interpreter.prefer_native := false`); the ones after it, in
the same process, do not, and run what they would have run without it (spec 015 FR84). The instance makes
the state the first one reads be there already. -/
open Lean
@[noinline] def held (x : α) : α := x
example : Inhabited Nat := inferInstance
set_option interpreter.prefer_native false in
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!"with it: {((held classExtension).toEnvExtension.getState env).importedEntries.size == env.header.moduleNames.size}"
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  for e in ← persistentEnvExtensionsRef.get do
    n := n + (e.toEnvExtension.getState env).importedEntries.size
  IO.println s!"without it: {decide (n > env.header.moduleNames.size)}"
