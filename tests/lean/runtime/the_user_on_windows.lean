-- on: windows (its user, and where its directories are)
import Std.Internal.UV.System

/-! What libuv says on Windows of the user and of the directories (spec 035 FR11): the user's name and directory are what Windows has,
whatever the variables say; the variable `USERPROFILE` comes first where the directory alone is asked for, and `HOME` isn't asked. -/

open Std.Internal.UV.System

def tell (n : String) (f : IO String) : IO Unit := do
  let said ← try f catch e => pure s!"throws {e}"
  IO.println s!"{n}: {said}"

#eval show IO Unit from do
  let user ← osGetPasswd
  let home ← osHomedir
  let name := (← IO.getEnv "USERNAME").getD ""
  tell "the user" (return s!"{user.username == name} {user.homedir == home} {repr user.uid} {repr user.gid} {repr user.shell}")
  osSetenv "USERNAME" "nobody"
  osSetenv "HOME" "C:\\home"
  tell "whatever the variables say" (return s!"{(← osGetPasswd).username == name} {(← osHomedir) == home}")
  osUnsetenv "USERPROFILE"
  tell "without one" (return s!"{(← osGetPasswd).homedir == home} {(← osHomedir) == home}")
  osSetenv "USERPROFILE" "Q:\\other"
  tell "with another" (return s!"{(← osGetPasswd).homedir == home} {← osHomedir}")
  osSetenv "USERPROFILE" "Q:"
  tell "with a short one" (return s!"{← osHomedir}")
  osSetenv "USERPROFILE" ""
  tell "with an empty one" (return s!"{← osHomedir}")
  -- (a short name is one in the directory that the process is in)
  let here := (← IO.currentDir).toString
  for dir in ["Q:\\tmp", "Q:\\tmp\\", "Q:\\", "Q:", "tmp", "Q:/tmp/", ""] do
    osSetenv "TMP" dir
    tell s!"the temporary directory, by {repr dir}" (return (← osTmpdir).replace here "HERE")
  osSetenv "TMP" "Q:\\none"
  tell "a file there" (return s!"{(← IO.FS.createTempFile).2}")
  tell "a directory there" (return s!"{← IO.FS.createTempDir}")
