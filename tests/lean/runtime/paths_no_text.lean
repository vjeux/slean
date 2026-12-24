/-! spec 010 FR84: a path is its bytes, whether they are a text or not: `unsafe` code and C code can make one that isn't. A
file with such a name is the one that's written, renamed, read and removed, and what is made of a path has its bytes. -/
unsafe def rawImpl (l : List UInt8) : String := String.fromUTF8 ⟨l.toArray⟩ lcProof
/-- The string of the bytes `l`. -/
@[implemented_by rawImpl, noinline] opaque raw (l : List UInt8) : String
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def path (l : List UInt8) : System.FilePath := ⟨raw l⟩
def some? (o : Option String) : String := match o with | some s => s!"some {bytes s}" | none => "none"

/-- `a/b<FF>c.d<FF>e`, a character cut off, a surrogate, a number past the last character, one behind a `/`. -/
def odd : List (List UInt8) :=
  [[0x61, 0x2f, 0x62, 0xff, 0x63, 0x2e, 0x64, 0xff, 0x65], [0xe2, 0x82, 0x61], [0xed, 0xa0, 0x80, 0x2e, 0x41],
   [0xf4, 0x90, 0x80, 0x80], [0x41, 0x2f, 0xe2, 0x82], [0x2f, 0x62, 0xff, 0x2f], [0x61, 0x2f, 0x62, 0xff]]
#eval odd.forM fun l => do
  let p := path l
  IO.println s!"{l}: parent {some? (p.parent.map System.FilePath.toString)} name {some? p.fileName} stem {some? p.fileStem} \
    extension {some? p.extension} {bytes (p.withExtension "x").toString} {bytes (p.addExtension "x").toString} \
    {bytes (p.withFileName "y").toString} {bytes ("y" / p : System.FilePath).toString} {bytes (p / "y").toString} \
    {bytes ((path [0x79]).withFileName p.toString).toString} {bytes ((path [0x79]).withExtension p.toString).toString} \
    {p.components.map bytes} {p.isAbsolute}"
#eval IO.println s!"{bytes (path [0xff] / path [0xfe]).toString}"

/-- The names in `dir`, as `ls` has them. -/
def names (dir : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "ls", args := #["-b", dir.toString], env := #[("LC_ALL", some "C")] }
  return out.stdout.replace "\n" " "
def said (act : IO Unit) (dir : System.FilePath) : IO String := do
  try act; return "done" catch e => return (toString e).replace dir.toString "DIR"
#eval IO.FS.withTempDir fun dir => do
  let files : List (List UInt8) := [[0xff], [0xe2, 0x82, 0x61], [0x41]]
  for l in files do IO.FS.writeFile (dir / path l) s!"{l}"
  IO.println (← names dir)
  for l in files do
    let p := dir / path l
    IO.println s!"{← IO.FS.readFile p} {← p.pathExists} {← p.isDir} {(← p.metadata).byteSize} {(← IO.FS.lines p).size}"
    IO.FS.rename p (dir / path (0x7a :: l))
  IO.println (← names dir)
  IO.FS.createDir (dir / path [0xff])
  IO.FS.createDirAll (dir / path [0xff] / path [0xfe])
  IO.FS.writeFile (dir / path [0xff] / path [0xfe] / "a") "in it"
  IO.println s!"{← names (dir / path [0xff])} {← names (dir / path [0xff] / path [0xfe])}"
  IO.println (← said (IO.FS.removeDir (dir / path [0xff])) dir)
  IO.println (← said (IO.FS.removeFile (dir / "A")) dir)
  IO.FS.removeFile (dir / path [0xff] / path [0xfe] / "a")
  IO.FS.removeDir (dir / path [0xff] / path [0xfe])
  IO.FS.removeDir (dir / path [0xff])
  for l in files do IO.FS.removeFile (dir / path (0x7a :: l))
  IO.println s!"{← names dir}{(← dir.readDir).size}"
  -- (what the system gives is a text again: a byte that is none comes as U+FFFD)
  IO.FS.writeFile (dir / path [0x61, 0xff]) ""
  IO.println s!"{(← dir.readDir).map IO.FS.DirEntry.fileName} {(← IO.FS.realPath (dir / path [0x61, 0xff])).fileName}"
  IO.FS.removeFile (dir / path [0x61, 0xff])

/-- What a process is told and says. -/
def out (cmd : String) (args : Array String) (env : Array (String × Option String)) : IO Unit := do
  let out ← IO.Process.output { cmd, args, env }
  IO.println s!"{out.exitCode} {bytes out.stdout}"
#eval out "sh" #["-c", "printf %s \"$1\" | od -An -tx1", "sh", raw [0x61, 0xff, 0x62]] #[]
#eval out "sh" #["-c", "printf %s \"$ODD\" | od -An -tx1"] #[("ODD", some (raw [0xe2, 0x82, 0x61]))]
#eval IO.FS.withTempDir fun dir => do
  IO.FS.createDir (dir / path [0xff])
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "touch here"], cwd := some (dir / path [0xff]) }
  IO.println s!"{out.exitCode} {← names (dir / path [0xff])}"
  IO.FS.removeFile (dir / path [0xff] / "here")
  IO.FS.removeDir (dir / path [0xff])
#eval return s!"{bytes (", ".intercalate [raw [0xff], raw [0x61, 0xfe]])} {bytes (toString [raw [0xff], "a"])} \
  {bytes (toString (raw [0xff], some (raw [0xfe, 0x20, 0x61])))}"
#eval return s!"{bytes (toString (IO.userError (raw [0x50, 0xff])))} {bytes (raw [0x50, 0xff, 0x0d, 0x0a, 0xfe]).crlfToLf}"
