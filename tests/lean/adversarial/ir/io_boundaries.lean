/-!
Adversarial IR test (spec 006 FR16, spec 010): the file system and stream operations at their edges: each on a
missing file, a directory, a file, no permission, a loop of links, names too long, empty or holding NUL; handles
of every mode read, written, cut and locked; lines and strings with NUL and bytes that are no UTF-8; standard
streams replaced; the environment's odd names. Errors are shown with their constructor, code, file and details.
-/

def show' : IO.Error → String
  | .alreadyExists f c d => s!"alreadyExists {f} {c} {d}"
  | .otherError c d => s!"otherError {c} {d}"
  | .resourceBusy c d => s!"resourceBusy {c} {d}"
  | .resourceVanished c d => s!"resourceVanished {c} {d}"
  | .unsupportedOperation c d => s!"unsupportedOperation {c} {d}"
  | .hardwareFault c d => s!"hardwareFault {c} {d}"
  | .unsatisfiedConstraints c d => s!"unsatisfiedConstraints {c} {d}"
  | .illegalOperation c d => s!"illegalOperation {c} {d}"
  | .protocolError c d => s!"protocolError {c} {d}"
  | .timeExpired c d => s!"timeExpired {c} {d}"
  | .interrupted f c d => s!"interrupted {f} {c} {d}"
  | .noFileOrDirectory f c d => s!"noFileOrDirectory {f} {c} {d}"
  | .invalidArgument f c d => s!"invalidArgument {f} {c} {d}"
  | .permissionDenied f c d => s!"permissionDenied {f} {c} {d}"
  | .resourceExhausted f c d => s!"resourceExhausted {f} {c} {d}"
  | .inappropriateType f c d => s!"inappropriateType {f} {c} {d}"
  | .noSuchThing f c d => s!"noSuchThing {f} {c} {d}"
  | .unexpectedEof => "unexpectedEof"
  | .userError s => s!"userError {s}"

def short (s : String) : String := if s.length > 300 then s!"{(s.take 100).toString}…{s.length} {s.hash}" else s

def try' (what : String) (act : IO String) : IO Unit := do
  let r ← act.toBaseIO
  match r with
  | .ok s => IO.println s!"{what}: ok {(short s).quote}"
  | .error e => IO.println s!"{what}: {(short (show' e)).quote} | {(short (toString e)).quote}"

def unit (act : IO Unit) : IO String := do act; return "()"

def names : List (String × String) := [
  ("missing", "nothing"), ("missing dir", "nothing/a"), ("file", "file"), ("file as dir", "file/a"), ("dir", "dir"),
  ("full dir", "full"), ("dir slash", "dir/"), ("file slash", "file/"), ("empty", ""), ("dot", "."), ("dotdot", ".."),
  ("NUL", "fi\x00le"), ("NUL first", "\x00"), ("loop", "loop"), ("in loop", "loop/a"), ("link", "link"),
  ("dangling", "dangling"), ("dir link", "dirlink"), ("closed file", "closed"), ("in closed dir", "closeddir/a"),
  ("closed dir", "closeddir"), ("long name", "".pushn 'x' 256), ("long path", "".pushn '/' 5000 ++ "x"),
  ("unicode", "é日𝔸"), ("dev null", "/dev/null"), ("proc", "/proc/version"), ("space", " ")]

def readAll (h : IO.FS.Handle) : IO String := do return s!"{(← h.readToEnd)}"

def meta' (m : IO.FS.Metadata) : String :=
  s!"{m.type matches .dir} {m.type matches .file} {m.type matches .symlink} {if m.type matches .file then m.byteSize else 0} {if m.type matches .file then m.numLinks else 0}"

def main : IO Unit := do
  let top ← IO.currentDir
  let d := top / "scratch"
  if ← d.pathExists then
    try IO.setAccessRights (d / "closeddir") { user := { read := true, write := true, execution := true } } catch _ => pure ()
    IO.FS.removeDirAll d
  IO.FS.createDir d
  IO.Process.setCurrentDir d
  let run (cmd : String) (args : Array String) : IO Unit := do discard <| IO.Process.run { cmd, args }
  let rights (all : Bool) : IO.FileRight := { user := { read := all, write := all, execution := all } }
  -- (the directory is made anew some 560 times, so without a program but where one of its links is gone: Lean has no function that makes one)
  let links := ["loop", "link", "dangling", "dirlink"]
  let setup : IO Unit := do
    let mut there := 0
    for e in ← System.FilePath.readDir "." do
      match (← e.path.symlinkMetadata).type with
      | .symlink => if links.contains e.fileName then there := there + 1 else IO.FS.removeFile e.path
      | .dir => IO.setAccessRights e.path (rights true); IO.FS.removeDirAll e.path
      | _ => IO.FS.removeFile e.path
    if there < links.length then
      run "sh" #["-c", "[ -L loop ] || ln -s loop loop; [ -L link ] || ln -s file link; [ -L dangling ] || ln -s nowhere dangling; [ -L dirlink ] || ln -s full dirlink"]
    for d in ["dir", "full", "closeddir"] do IO.FS.createDir d
    for (f, text) in [("file", "hello\n"), ("full/a", "a\n"), ("closed", "c\n"), ("closeddir/a", "x\n"), ("é日𝔸", "u\n")] do
      IO.FS.writeFile f text
    for f in ["closed", "closeddir"] do IO.setAccessRights f (rights false)
  setup
  for (n, f) in names do
    let p : System.FilePath := f
    try' s!"metadata {n}" (meta' <$> p.metadata)
    try' s!"symlinkMetadata {n}" (meta' <$> p.symlinkMetadata)
    IO.println s!"pathExists {n}: {← p.pathExists} {← p.isDir}"
    try' s!"realPath {n}" (do return (toString (← IO.FS.realPath p)).replace (toString top) "TOP")
    try' s!"readDir {n}" (do
      let es ← p.readDir
      if f == ".." || f.startsWith "/" then return "…" else
      return s!"{(es.map fun e => s!"{e.root}|{e.fileName}|{e.path}").qsort (· < ·)}")
    for (m, mode) in [("read", IO.FS.Mode.read), ("readWrite", .readWrite), ("writeNew", .writeNew), ("write", .write), ("append", .append)] do
      if !f.startsWith "/" || m == "read" then
        try' s!"open {m} {n}" (unit (discard <| IO.FS.Handle.mk p mode))
        if m != "read" then setup
    if !f.startsWith "/" then
      try' s!"readFile {n}" (IO.FS.readFile p)
      try' s!"readBinFile {n}" (do return s!"{← IO.FS.readBinFile p}")
      try' s!"lines {n}" (do return s!"{← IO.FS.lines p}")
      try' s!"writeFile {n}" (unit (IO.FS.writeFile p "new")); setup
      try' s!"createDir {n}" (unit (IO.FS.createDir p)); setup
      if f != "" && f != "." && f != ".." then try' s!"createDirAll {n}" (unit (IO.FS.createDirAll p)); setup
      if f != "." && f != ".." then
        try' s!"removeDir {n}" (unit (IO.FS.removeDir p)); setup
      try' s!"removeFile {n}" (unit (IO.FS.removeFile p)); setup
      for (n2, f2) in [("missing", "other"), ("file", "file"), ("dir", "dir"), ("full dir", "full"), ("NUL", "\x00"), ("in closed dir", "closeddir/b"), ("empty", "")] do
        if f != "." && f != ".." then
          try' s!"rename {n} to {n2}" (unit (IO.FS.rename p f2)); setup
        try' s!"hardLink {n} to {n2}" (unit (IO.FS.hardLink p f2)); setup
      if f != "." && f != ".." && f != "dir/" then
        try' s!"setAccessRights {n}" (unit (IO.setAccessRights p { user := { read := true } })); setup
  -- handles
  let bytes (b : ByteArray) : String := s!"{b}"
  for (m, mode) in [("read", IO.FS.Mode.read), ("readWrite", .readWrite), ("write", .write), ("append", .append)] do
    setup
    let h ← IO.FS.Handle.mk "file" mode
    try' s!"{m}: read 3" (bytes <$> h.read 3)
    try' s!"{m}: read 0" (bytes <$> h.read 0)
    try' s!"{m}: write" (unit (h.putStr "XY"))
    try' s!"{m}: flush" (unit h.flush)
    try' s!"{m}: read 100" (bytes <$> h.read 100)
    try' s!"{m}: read at the end" (bytes <$> h.read 100)
    try' s!"{m}: getLine at the end" h.getLine
    try' s!"{m}: rewind" (unit h.rewind)
    try' s!"{m}: getLine" h.getLine
    try' s!"{m}: getLine again" h.getLine
    try' s!"{m}: write empty" (unit (h.write ⟨#[]⟩))
    try' s!"{m}: write bytes" (unit (h.write ⟨#[0, 255, 10]⟩))
    try' s!"{m}: rewind" (unit h.rewind)
    try' s!"{m}: truncate" (unit h.truncate)
    try' s!"{m}: flush" (unit h.flush)
    try' s!"{m}: isTty" (toString <$> h.isTty)
    try' s!"{m}: tryLock" (toString <$> h.tryLock)
    let h2 ← IO.FS.Handle.mk "file" .read
    try' s!"{m}: second tryLock" (toString <$> h2.tryLock)
    try' s!"{m}: second tryLock shared" (toString <$> h2.tryLock (exclusive := false))
    try' s!"{m}: unlock" (unit h.unlock)
    try' s!"{m}: second tryLock" (toString <$> h2.tryLock (exclusive := false))
    try' s!"{m}: tryLock shared" (toString <$> h.tryLock (exclusive := false))
    try' s!"{m}: tryLock" (toString <$> h.tryLock)
    try' s!"{m}: unlock twice" (unit (do h.unlock; h.unlock; h2.unlock))
    try' s!"{m}: the file" (bytes <$> IO.FS.readBinFile "file")
  -- contents
  let contents : List (String × List UInt8) := [
    ("empty", []), ("no newline", [97, 98]), ("newline", [10]), ("two lines", [97, 10, 98, 10]), ("crlf", [97, 13, 10, 98]),
    ("NUL", [97, 0, 98, 10, 0]), ("invalid", [97, 255, 98, 10, 0xc3, 10, 0xe2, 0x82, 10, 0xed, 0xa0, 0x80, 10, 0xf4, 0x90, 0x80, 0x80]),
    ("cut in a character", [0xc3, 0xa9, 0xe2, 0x82]), ("many", List.replicate 5000 0xc3 ++ [10, 65])]
  for (n, c) in contents do
    IO.FS.writeBinFile "c" ⟨c.toArray⟩
    try' s!"readFile {n}" (IO.FS.readFile "c")
    try' s!"readBinFile {n}" (bytes <$> IO.FS.readBinFile "c")
    try' s!"lines {n}" (do return s!"{← IO.FS.lines "c"}")
    let h ← IO.FS.Handle.mk "c" .read
    for i in [0:6] do try' s!"getLine {i} {n}" h.getLine
    h.rewind
    try' s!"readToEnd {n}" h.readToEnd
    h.rewind
    try' s!"readBinToEnd {n}" (bytes <$> h.readBinToEnd)
    let s := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk "c" .read)
    try' s!"stream getLine {n}" s.getLine
    try' s!"stream read {n}" (bytes <$> s.read 2)
  for n in [65535, 65536, 65537, 131072, 200001] do
    IO.FS.writeBinFile "big" ⟨(Array.range n).map (·.toUInt8)⟩
    let h ← IO.FS.Handle.mk "big" .read
    let a ← h.read 1000000
    let b ← h.read 10
    h.rewind
    let c ← h.read (n - 1).toUSize
    let e ← h.read 10
    IO.println s!"big {n}: {a.size} {a.hash} {b} {c.size} {c.hash} {e} {(← IO.FS.readBinFile "big").hash}"
  let full ← IO.FS.Handle.mk "/dev/full" .write
  try' "/dev/full putStr" (unit (full.putStr "x"))
  try' "/dev/full flush" (unit full.flush)
  try' "/dev/full flush again" (unit full.flush)
  try' "/dev/full big" (unit (full.putStr ("".pushn 'x' 100000)))
  -- standard streams
  let out ← IO.FS.Stream.ofBuffer <$> IO.mkRef { data := "in\x00put\nsecond".toUTF8 }
  let old ← IO.setStdin out
  try' "stdin" (do return s!"{(← (← IO.getStdin).getLine).quote} {(← (← IO.getStdin).getLine).quote} {(← (← IO.getStdin).getLine).quote}")
  discard <| IO.setStdin old
  let (o, r) ← IO.FS.withIsolatedStreams (do IO.print "a\x00é"; IO.eprint "b"; (← IO.getStdout).flush; return 7)
  IO.println s!"{o.quote} {r}"
  -- the environment, the temporary directory
  for v in ["", "=", "A=B", "\x00", "HOME\x00", "NO_SUCH_VARIABLE_é"] do IO.println s!"getEnv {v.quote}: {(← IO.getEnv v).isSome}"
  let (h, p) ← IO.FS.createTempFile
  h.putStr "é"; h.rewind
  IO.println s!"{← h.readToEnd} {(p.fileName.getD "").length} {((p.fileName.getD "").take 4).toString} {← p.pathExists}"
  IO.FS.removeFile p
  let p ← IO.FS.createTempDir
  IO.println s!"{(p.fileName.getD "").length} {((p.fileName.getD "").take 4).toString} {← p.isDir}"
  IO.FS.removeDir p
  try' "withTempFile" (IO.FS.withTempFile fun h _ => do h.putStr "z"; h.rewind; h.readToEnd)
  let a ← IO.monoNanosNow; let b ← IO.monoMsNow; let c ← IO.monoNanosNow
  IO.println s!"{decide (a / 1000000 ≤ b)} {decide (b ≤ c / 1000000)} {(← IO.getRandomBytes 0).size} {(← IO.getRandomBytes 33).size}"
  IO.Process.setCurrentDir top
  try' "setCurrentDir" (unit (IO.Process.setCurrentDir "nothing"))
  try' "setCurrentDir NUL" (unit (IO.Process.setCurrentDir "scratch\x00z"))
  IO.println ((← IO.currentDir) == top)
