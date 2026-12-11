import Lean.Parser.Extension
/-!
spec 024 FR11: `Parser.registerAliasCore` accepts registrations whenever `Lean.initializing` holds,
which includes running imported modules' `initialize` declarations (`withImporting`): Mathlib
registers parser aliases from `initialize` at import. slean's port once checked `IO.initializing`
alone and failed `import Mathlib` with "aliases can only be registered during initialization".
Outside initialization and importing, registration is refused with Lean's message.
-/
open Lean Parser

#eval show IO Unit from do
  withImporting do
    registerAlias `sleanTestAliasImporting `Lean.Parser.skip (AliasValue.const skip)
  IO.println s!"{← isParserAlias `sleanTestAliasImporting}"

#eval show IO Unit from do
  try registerAlias `sleanTestAliasLate `Lean.Parser.skip (AliasValue.const skip)
  catch e => IO.println s!"{e}"
  IO.println s!"{← isParserAlias `sleanTestAliasLate}"
