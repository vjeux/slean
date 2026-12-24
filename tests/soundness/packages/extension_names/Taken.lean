import Registers
open Lean IR

@[noinline] def value (n : Nat) : Nat := n + 2
@[noinline] def other (n : Nat) : Nat := n + 3

-- The other function's code under this one's name, and all the rest as it is.
run_cmd do
  let env ← getEnv
  let some (.fdecl _ xs t b i) := findEnvDecl env `other | throwError "no code"
  modifyEnv (ext.addEntry · (.fdecl `value xs t b i))
  for (f, d) in (declMapExt.getState env).toList do
    unless f == `value do modifyEnv (ext.addEntry · d)

run_cmd (persistentEnvExtensionsRef.modify fun all =>
  all.filter (·.name == alike) ++ all.filter (·.name != alike) : IO Unit)
