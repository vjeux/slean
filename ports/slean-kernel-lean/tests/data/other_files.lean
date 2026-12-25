import Lean
import One
open Lean Elab Command

/-! spec 014 FR104: environments that have the module `One` from another file than its name leads to. (The test runs what stands here once
with each of the cases below it, beside a module `One` that says `def one : Nat := 1`, and another one in `other` that says 2.) -/

/-- What this file imports, with the module `One` from `file`. -/
def importedFrom (file : System.FilePath) : CommandElabM Environment := do
  importModules (← getEnv).header.imports {} (leakEnv := true) (arts := .insert {} `One ⟨#[#[file]]⟩)

/-- `env` with a theorem that `one` is `n`. -/
def add (n : Nat) (env : Environment) : CommandElabM Environment := do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``one) (mkRawNatLit n)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)
  match env.addDeclCore 0 0 (.thmDecl { name := `t, levelParams := [], type, value }) none with
  | .ok env => return env
  | .error _ => throwError "`one` isn't {n}"

-- case: another file
run_cmd do setEnv (← add 2 (← importedFrom "other/One.olean"))
-- writes: import failed: the module 'One' was read from 'other/One.olean', and its name leads to '

-- case: the file itself
/-! By another path than the one that the search path gives. -/
run_cmd do setEnv (← add 1 (← importedFrom "other/../One.olean"))
-- ends: well

-- case: a copy
/-! Whoever imports the module reads the same. -/
run_cmd do
  IO.FS.writeBinFile "other/Copy.olean" (← IO.FS.readBinFile "One.olean")
  setEnv (← add 1 (← importedFrom "other/Copy.olean"))
-- ends: well

-- case: another search path
run_cmd do
  let path ← searchPathRef.get
  searchPathRef.set ("other" :: path)
  let env ← importModules (← getEnv).header.imports {} (leakEnv := true)
  searchPathRef.set path
  setEnv (← add 2 env)
-- writes: import failed: the module 'One' was read from 'other/One.olean', and its name leads to '

-- case: its own imports, read again since
/-! The file of a module that was read is known, whatever was read since by the same path. -/
run_cmd do
  discard <| importedFrom "other/One.olean"
  discard <| importModules (← getEnv).header.imports {} (leakEnv := true)
  writeModule ((← getEnv).setMainModule `Written) "Written.olean"
  IO.FS.removeFile "Written.olean"
-- ends: well

-- case: a module that the file writes itself
run_cmd do
  let env ← add 2 (← importedFrom "other/One.olean")
  try
    writeModule (env.setMainModule `Written) "Written.olean"
  catch e =>
    logInfo (((← e.toMessageData.toString).splitOn ", and").headD "")
  if ← System.FilePath.pathExists "Written.olean" then throwError "a file is there"
-- says: import failed: the module 'One' was read from 'other/One.olean'
-- ends: well

-- case: by the path that the module's file would have
/-! The module lies in the library's one file; the import is given the paths that stock Lean has for it. -/
run_cmd do
  let file ← findOLean `Init.Prelude
  let parts := #[file, file.withExtension "olean.server", file.withExtension "olean.private"]
  let env ← importModules #[{ module := `Init.Prelude }] {} (leakEnv := true) (arts := .insert {} `Init.Prelude ⟨#[parts]⟩)
  writeModule (env.setMainModule `Written) "Written.olean"
  IO.FS.removeFile "Written.olean"
-- ends: well

-- case: another file for a while
/-! By its name the module is the right one again. -/
run_cmd do
  IO.FS.writeBinFile "for_a_while" (← IO.FS.readBinFile "other/One.olean")
  IO.FS.hardLink "One.olean" "right"
  IO.FS.rename "for_a_while" "One.olean"
  let env ← importModules (← getEnv).header.imports {} (leakEnv := true)
  IO.FS.rename "right" "One.olean"
  setEnv (← add 2 env)
-- writes: One.olean', which was replaced since
