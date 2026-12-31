import Lean
#eval show IO Unit from do
  let (h, path) ← IO.FS.createTempFile
  h.putStrLn "once"
  h.flush
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn "twice"
  h.flush
  IO.print (← IO.FS.readFile path)
  IO.FS.removeFile path
theorem t : 1 = 1 := rfl
