-- check-output
import Lean
/-!
An error in the interpreter that nothing catches ends `lean`, with the words of the C++ runtime that Lean's releases have. Here
an extension's `addImportedFn` calls a function that the import doesn't have: the compiler took one that it had made for the
module `One`, which `Two` imports `all` and its importer doesn't see. (slean ended with another C++ runtime's words: spec 015 FR1.)
-/
open Lean

namespace AnImportThatEndsLean

/-- A module with the extension `name`, whose `addImportedFn` adds up what the imports have. -/
def extension (name imports : String) : String :=
  s!"module\npublic meta import Lean\npublic import Lean\n{imports}public section\n" ++
  s!"meta initialize {name} : Lean.SimplePersistentEnvExtension Nat Nat ←\n" ++
  s!"  Lean.registerSimplePersistentEnvExtension \{ name := `{name}, addEntryFn := (· + ·), " ++
  "addImportedFn := fun a => a.foldl (fun s b => b.foldl (· + ·) s) 0 }\n"

def run : IO Unit := do
  let dir ← IO.FS.createTempDir
  let lean (args : Array String) : IO Unit := do
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString, args, cwd := dir, env := #[("LEAN_PATH", some ".")] }
    IO.println s!"{args.back!}: exit {out.exitCode} {out.stdout}{out.stderr}"
  for (name, text) in [("One", extension "one" ""), ("Two", extension "two" "import all One\n")] do
    IO.FS.writeFile (dir / s!"{name}.lean") text
    lean #["-o", s!"{name}.olean", s!"{name}.lean"]
  for (name, text) in [("Seen", "module\nimport all One\nimport Two\n#eval 1\n"), ("Unseen", "module\nimport Two\n#eval 1\n")] do
    IO.FS.writeFile (dir / s!"{name}.lean") text
    lean #[s!"{name}.lean"]
  IO.FS.removeDirAll dir

end AnImportThatEndsLean

#eval AnImportThatEndsLean.run
