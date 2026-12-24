-- lean_exe: supportInterpreter = true
module
import all Lake.Build.Run
import all Lake.Config.InstallPath
import all Lake.Toml.Elab.Value
import all Lake.Build.InitFacets
public import Lake
open Lean
/-!
spec 002 FR36: functions of Lake's that a program linked with it calls, on arguments that Lake never passes them: numbers past 2^64,
places inside a character, a text that isn't between two characters. And Lake's tables of facets, whose trees have the shape
that inserting in the source's order gives. (A program has Lake's own compiled code; `lean` runs the definitions.)
-/

def numbers : List Nat := [0, 1, 999, 1000, 1001, 1950, 9999, 10000, 10001, 2^32, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^70, 10^30]

/-- A tree map's keys as its nodes hold them. -/
def shape {β : Name → Type u} : Std.DTreeMap.Internal.Impl Name β → String
  | .leaf => "·"
  | .inner n k _ l r => s!"({shape l} {k}:{n} {shape r})"

public def main : IO Unit := do
  for n in numbers do IO.println s!"{n} ms: {Lake.Monitor.reportJob.formatTime n}"
  for s in ["leanprover/lean4:v4.36.0", "é/a:b", "", "∀:∀/∀", "😀/😀"] do
    IO.println s!"{repr s}: {(List.range 9 ++ [2^63, 2^64, 2^64 + 1]).map fun p => (Lake.toolchain2Dir.go s "x" ⟨p⟩).toString}"
  for c in ['0', '9', 'a', 'F', 'g', '/', ':', '`', '\x00', 'é', '∀', '😀'] do
    IO.println s!"{repr c}: {Lake.Toml.decodeHexDigit c}"
  for (s, b, e) in [("0x1F", 2, 4), ("0x1F", 3, 2^63), ("é1F", 1, 4), ("é1F", 2, 4), ("é1F", 4, 2), ("g:`é∀", 0, 8), ("", 0, 0), ("", 1, 1), ("1F", 2^64, 2^64)] do
    IO.println s!"{repr s} from {b} to {e}: {Lake.Toml.decodeHexDigits ⟨s, ⟨b⟩, ⟨e⟩⟩}"
  let env ← mkEmptyEnvironment
  for s in ["é1\\n2", "😀x", "a\\é", "\\u00E9é", "\\ud800", "é\\\n  ∀", ""] do
    let read (p : Nat) : IO String := do
      try return (← (Lake.Toml.elabBasicStringCore s ⟨p⟩ "x").toIO { fileName := "", fileMap := default } { env }).1.quote
      catch e => return e.toString
    IO.println s!"{repr s}: {← (List.range 9 ++ [2^63, 2^64, 2^64 + 1]).mapM read}"
  IO.println (shape Lake.Module.initFacetConfigs.inner)
  IO.println (shape Lake.Package.initFacetConfigs.inner)
  IO.println (shape Lake.LeanLib.initFacetConfigs.inner)
  IO.println (shape Lake.LeanExe.initFacetConfigs.inner)
  IO.println (shape Lake.ExternLib.initFacetConfigs.inner)
  IO.println (shape Lake.InputFile.initFacetConfigs.inner)
  IO.println (shape Lake.InputDir.initFacetConfigs.inner)
  IO.println (shape Lake.initFacetConfigs.inner)
