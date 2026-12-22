/-! The errors and small answers of Lean's file and system functions, printed with the error's
constructor: they differ between Lean versions. The expected output is stock Lean's. -/
def kind : IO.Error → String
  | .alreadyExists f c d => s!"alreadyExists {f} {c} {d}" | .otherError c d => s!"otherError {c} {d}"
  | .resourceBusy c d => s!"resourceBusy {c} {d}" | .resourceVanished c d => s!"resourceVanished {c} {d}"
  | .unsupportedOperation c d => s!"unsupportedOperation {c} {d}" | .hardwareFault c d => s!"hardwareFault {c} {d}"
  | .unsatisfiedConstraints c d => s!"unsatisfiedConstraints {c} {d}" | .illegalOperation c d => s!"illegalOperation {c} {d}"
  | .protocolError c d => s!"protocolError {c} {d}" | .timeExpired c d => s!"timeExpired {c} {d}"
  | .interrupted f c d => s!"interrupted {f} {c} {d}" | .noFileOrDirectory f c d => s!"noFileOrDirectory {f} {c} {d}"
  | .invalidArgument f c d => s!"invalidArgument {f} {c} {d}" | .permissionDenied f c d => s!"permissionDenied {f} {c} {d}"
  | .resourceExhausted f c d => s!"resourceExhausted {f} {c} {d}" | .inappropriateType f c d => s!"inappropriateType {f} {c} {d}"
  | .noSuchThing f c d => s!"noSuchThing {f} {c} {d}" | .unexpectedEof => "unexpectedEof" | .userError s => s!"userError {s}"
def t (what : String) (x : IO String) : IO Unit := do
  let dir := s!"/tmp/slean-io-errors-{← IO.Process.getPID}"
  let say (s : String) := IO.println <| ((s.replace dir "DIR").replace "\n" "\\n").replace "\x00" "\\0"
  try say s!"{what}: {← x}" catch e => say s!"{what}: {kind e} | {e}"
def main : IO Unit := do
  let d : System.FilePath := s!"/tmp/slean-io-errors-{← IO.Process.getPID}"
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDir d
  t "read missing" (IO.FS.readFile "/no/such")
  t "read dir" (IO.FS.readFile "/tmp")
  t "through a file" (IO.FS.readFile "/etc/passwd/x")
  t "long name" (IO.FS.readFile ("/tmp/" ++ String.ofList (List.replicate 300 'a')))
  t "createDir exists" (do IO.FS.createDir d; return "ok")
  t "removeDir not empty" (do IO.FS.writeFile (d / "a") "x"; IO.FS.removeDir d; return "ok")
  t "removeFile missing" (do IO.FS.removeFile (d / "zz"); return "ok")
  t "removeFile on dir" (do IO.FS.removeFile d; return "ok")
  t "rename missing" (do IO.FS.rename (d / "q") (d / "r"); return "ok")
  t "rename onto dir" (do IO.FS.rename (d / "a") d; return "ok")
  t "hardLink missing" (do IO.FS.hardLink (d / "q") (d / "r"); return "ok")
  t "hardLink exists" (do IO.FS.writeFile (d / "b") "y"; IO.FS.hardLink (d / "a") (d / "b"); return "ok")
  t "readDir file" (do return s!"{(← (d / "a").readDir).size}")
  t "readDir missing" (do return s!"{(← (d / "nope").readDir).size}")
  t "metadata missing" (do return s!"{(← (d / "nope").metadata).byteSize}")
  t "metadata" (do return s!"{(← (d / "a").metadata).byteSize}")
  t "realPath missing" (do return s!"{← IO.FS.realPath (d / "nope" / ".." / "a")}")
  t "realPath" (do return s!"{← IO.FS.realPath (d / ".." / (d.fileName.getD "") / "a")}")
  t "write to read handle" (do let h ← IO.FS.Handle.mk (d / "a") .read; h.putStr "x"; h.flush; return "ok")
  t "read from write handle" (do let h ← IO.FS.Handle.mk (d / "w") .write; h.getLine)
  t "writeNew exists" (do let _ ← IO.FS.Handle.mk (d / "a") .writeNew; return "ok")
  t "invalid utf8" (do IO.FS.writeBinFile (d / "u") ⟨#[0xff, 0xfe]⟩; IO.FS.readFile (d / "u"))
  t "getLine invalid utf8" (do let h ← IO.FS.Handle.mk (d / "u") .read; return s!"{(← h.getLine).utf8ByteSize} bytes")
  t "truncate" (do let h ← IO.FS.Handle.mk (d / "a") .readWrite; h.truncate; h.putStr "abc"; h.rewind; h.getLine)
  t "tryLock" (do let h ← IO.FS.Handle.mk (d / "a") .read; let g ← IO.FS.Handle.mk (d / "a") .read; h.lock; let r ← g.tryLock; h.unlock; return s!"{r} {← g.tryLock}")
  t "chdir" (do IO.Process.setCurrentDir (d / "nope"); return "ok")
  t "NUL in name" (IO.FS.readFile "/tmp/a\x00b")
  t "random" (do return s!"{(← IO.getRandomBytes 5).size}")
  t "temp" (do let (h, p) ← IO.FS.createTempFile; h.putStr "z"; h.flush; let r ← IO.FS.readFile p; IO.FS.removeFile p; return r)
  t "kill gone" (do let c ← IO.Process.spawn { cmd := "true", setsid := true }; discard c.wait; c.kill; return "ok")
  t "user error" (throw <| IO.userError "u")
  IO.FS.removeDirAll d
