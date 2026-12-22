import Lake
open Lake DSL
package daemon
/- starts a server and doesn't wait for it -/
target server : Unit := do
  Job.async do
    let _ ← IO.Process.spawn { cmd := "sleep", args := #["100000"], stdin := .null, stdout := .null, stderr := .null }
    IO.FS.writeFile "started" "yes"
@[default_target] lean_lib Crash
@[default_target] lean_lib Fine
@[default_target] target all : Unit := do server.fetch
