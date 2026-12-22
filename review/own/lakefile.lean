import Lake
open Lake DSL
package own
def note (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "log" .append
  h.putStr (s ++ "\n")
/- writes what it does itself, without a command -/
target slow : Unit := do
  Job.async do
    note "start"
    IO.sleep 8000
    note "end"
@[default_target] lean_lib Crash
@[default_target] lean_lib Fine
@[default_target] target all : Unit := do slow.fetch
