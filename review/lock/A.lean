partial def deep (n : Nat) : Nat := deep (n + 1) + 1
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "the.lock" .write
  h.lock
  try IO.println s!"{deep (← IO.monoMsNow)}"
  finally h.unlock
