module
import all Lake.Build.Run
import all Lake.Config.InstallPath
import all Lake.Toml.Elab.Value
public meta import Lake
public meta import Lean
public import Lake
open Lean
/-!
spec 002 FR36: a file that loads Lake's own library has Lake's attributes and environment extensions, as stock Lean has them, and gets
from Lake's functions what their definitions give, for arguments too that Lake never passes: numbers past 2^64, places inside a
character. (Which code a function has here is settled as it's first called, so the library comes first.)
-/

meta def numbers : List Nat := [0, 1, 999, 1000, 1001, 1950, 9999, 10000, 10001, 2^32, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^70, 10^30]

meta def shown : IO Unit := do
  for n in numbers do IO.println s!"{n} ms: {Lake.Monitor.reportJob.formatTime n}"
  for s in ["leanprover/lean4:v4.36.0", "é/a:b", "", "∀:∀/∀"] do
    IO.println s!"{repr s}: {(List.range 8 ++ [2^63, 2^64, 2^64 + 1]).map fun p => (Lake.toolchain2Dir.go s "x" ⟨p⟩).toString}"
  for c in ['0', '9', 'a', 'F', 'g', '/', ':', '`', '\x00', 'é', '∀', '😀'] do
    IO.println s!"{repr c}: {Lake.Toml.decodeHexDigit c}"
  for v in ["1.2.3", "v1.2", "1.2.3-rc1", "999999999999999999999.0.0", "", "1..2"] do
    IO.println s!"{repr v}: {match Lake.StdVer.parse v with | .ok v => v.toString | .error e => s!"error {e}"}"

meta def registered : CoreM Unit := do
  let extensions := (← persistentEnvExtensionsRef.get).filterMap fun e => if (`Lake).isPrefixOf e.name then some e.name else none
  IO.println s!"{extensions.size} extensions of Lake's: {extensions.qsort Name.lt}"
  IO.println s!"attributes: {[`package, `target, `default_target, `script, `lean_lib, `facet].filter (← attributeMapRef.get).contains}"

#eval registered

run_cmd do
  let toolchain := (← IO.appPath).parent.get!.parent.get!
  let its := if System.Platform.isWindows then "bin/libLake_shared.dll" else if System.Platform.isOSX then "lib/lean/libLake_shared.dylib" else "lib/lean/libLake_shared.so"
  -- (stock Lean has the library then, and says that its extensions came too late)
  try loadPlugin (toolchain / its) catch e => logInfo m!"{e.toMessageData}"

#eval shown
#eval registered
