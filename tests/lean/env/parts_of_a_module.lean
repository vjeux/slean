-- check-output
import Lean
/-!
A module of the module system has its data in three files, `.olean`, `.olean.server` and `.olean.private`, and its code in
`.ir.sig` and `.ir`. An import that loads the module opens all three, whatever it reads there: one that's missing, empty or no
part of a module is refused, and so are the two of its code where the import needs that. slean opened only the parts that the
import reads, so a module whose private part was gone was imported in silence (spec 003 FR18, spec 017 FR65).
-/
open Lean

namespace PartsOfAModule

def files : List String := [".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir"]

/-- What a file is made into, and how that's called. -/
def harms : List (String × (System.FilePath → IO Unit)) := [
  ("missing", fun f => IO.FS.removeFile f),
  ("empty", fun f => IO.FS.writeFile f ""),
  ("text", fun f => IO.FS.writeFile f ("not a part of any module\n".pushn 'x' 300)),
  ("of another version", fun f => do
    let bytes ← IO.FS.readBinFile f
    IO.FS.writeBinFile f (bytes.set! 5 99))]

/-- The files that import `M`: how, and their text. -/
def importers : List (String × String) := [
  ("import", "module\nimport M\n#check pub\n"),
  ("public import", "module\npublic import M\n#check pub\n"),
  ("meta import", "module\nmeta import M\n#eval atCompile\n"),
  ("import all", "module\nimport all M\n#print hid\n"),
  ("import all of what came plainly before", "module\nimport P\nimport all M\n#print hid\n"),
  ("import, no module", "import M\n#print hid\n"),
  ("import of what has it public", "module\nimport P\n#check pub\n"),
  ("import of what has it private", "module\nimport N\n#check n\n")]

def modules : List (String × String) := [
  ("M", "module\npublic def pub : Nat := 1\ndef hid : Nat := 2\npublic meta def atCompile : Nat := 3\n"),
  ("P", "module\npublic import M\n"),
  ("N", "module\nimport M\npublic def n : Nat := pub\n")]

/-- `lean args` in `dir`: its exit code and what it says, without where it is. -/
def lean (dir : System.FilePath) (args : Array String) : IO String := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString, args, cwd := dir
    env := #[("LEAN_PATH", some "."), ("SLEAN_PACK", some "0"), ("LEAN_NUM_THREADS", some "2")] }
  let home := (← IO.appDir).parent.getD "."
  let said := (out.stdout ++ out.stderr).replace home.toString "<Lean>"
  return s!"exit {out.exitCode}: {said.trimAscii}"

/-- Every importer, in a copy of `dir` in which `harm` was done. -/
def ask (dir : System.FilePath) (what : String) (harm : System.FilePath → IO Unit) : IO (List String) := do
  let copy ← IO.FS.createTempDir
  for f in ← dir.readDir do
    IO.FS.writeBinFile (copy / f.fileName) (← IO.FS.readBinFile f.path)
  harm copy
  let mut said := [what]
  for (how, _) in importers, i in [0:importers.length] do
    said := said ++ [s!"  {how}: {← lean copy #[s!"U{i}.lean"]}"]
  IO.FS.removeDirAll copy
  return said

unsafe def run : IO Unit := do
  let dir ← IO.FS.createTempDir
  for (m, text) in modules do
    IO.FS.writeFile (dir / s!"{m}.lean") text
    let said ← lean dir #["-o", s!"{m}.olean", s!"{m}.lean"]
    unless said == "exit 0: " do throw <| IO.userError s!"{m}: {said}"
  for (_, text) in importers, i in [0:importers.length] do IO.FS.writeFile (dir / s!"U{i}.lean") text
  let mut asked := [← IO.asTask (ask dir "as they are" fun _ => pure ())]
  for f in files do
    for (how, harm) in harms do
      asked := asked ++ [← IO.asTask (ask dir s!"M{f} {how}" fun copy => harm (copy / s!"M{f}"))]
  for t in asked do
    for l in ← IO.ofExcept t.get do IO.println l
  -- how many files an import of `M` has open
  searchPathRef.modify (dir :: ·)
  for level in [OLeanLevel.exported, .server, .private] do
    for i in [({ module := `M } : Import), { module := `M, isMeta := true }, { module := `M, importAll := true }] do
      let env ← importModules #[i] {} (level := level)
      let of := env.header.regions.filterMap fun r => r.filePath.fileName
      IO.println s!"{repr level}, {i}: {of.filter (·.startsWith "M.")}"
  IO.FS.removeDirAll dir

end PartsOfAModule

#eval PartsOfAModule.run
