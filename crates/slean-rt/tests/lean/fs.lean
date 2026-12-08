/-! File system operations on the runtime: directories, metadata, rename, hard links, removal,
temporary files and directories, real paths, and the errors of missing files. -/

def tryIO (tmp : System.FilePath) (what : String) (act : IO Unit) : IO Unit := do
  try act catch e => IO.println s!"{what}: error: {(toString e).replace tmp.toString "<tmp>"}"

def main : IO Unit := do
  let tmp ← IO.FS.createTempDir
  let d := tmp / "dir"
  IO.FS.createDir d
  IO.FS.writeFile (d / "a.txt") "alpha"
  IO.FS.writeFile (d / "b.txt") "beta!"
  IO.FS.createDir (d / "sub")
  let entries := (← d.readDir).map (·.fileName) |>.qsort (· < ·)
  IO.println s!"readDir: {entries}"
  let m ← (d / "a.txt").metadata
  IO.println s!"metadata: size {m.byteSize} type {repr m.type}"
  IO.println s!"dir type: {repr (← (d / "sub").metadata).type}"
  IO.println s!"isDir: {← (d / "sub").isDir} {← (d / "a.txt").isDir} exists: {← (d / "none").pathExists}"
  IO.FS.rename (d / "a.txt") (d / "c.txt")
  IO.println s!"after rename: {← IO.FS.readFile (d / "c.txt")} {← (d / "a.txt").pathExists}"
  IO.FS.hardLink (d / "c.txt") (d / "link.txt")
  IO.println s!"hard link: {← IO.FS.readFile (d / "link.txt")} nlink {(← (d / "c.txt").metadata).numLinks}"
  let real ← IO.FS.realPath (d / "sub" / ".." / "c.txt")
  IO.println s!"realPath ends with dir/c.txt: {real.toString.endsWith "/dir/c.txt"}"
  IO.FS.removeFile (d / "link.txt")
  IO.FS.removeDir (d / "sub")
  IO.println s!"after removal: {(← d.readDir).map (·.fileName) |>.qsort (· < ·)}"
  tryIO tmp "readFile missing" do discard <| IO.FS.readFile (d / "missing.txt")
  tryIO tmp "removeFile missing" do IO.FS.removeFile (d / "missing.txt")
  tryIO tmp "createDir existing" do IO.FS.createDir d
  tryIO tmp "metadata missing" do discard <| (d / "missing").metadata
  tryIO tmp "readDir missing" do discard <| (d / "missing").readDir
  let (h, p) ← IO.FS.createTempFile
  h.putStr "temporary"
  h.flush
  IO.println s!"temp file: {← IO.FS.readFile p} in {p.parent.isSome}"
  IO.FS.removeFile p
  IO.FS.removeDirAll tmp
  IO.println s!"cleaned up: {!(← tmp.pathExists)}"
