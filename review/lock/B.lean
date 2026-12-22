#eval show IO Unit from do
  IO.sleep 6000
  let h ← IO.FS.Handle.mk "the.lock" .write
  h.lock
  IO.println "B has the lock"
