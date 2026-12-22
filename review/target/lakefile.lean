import Lake
open Lake DSL
package tgt
target slow : Unit := do
  Job.async do
    proc { cmd := "sh", args := #["-c", "echo start $$ >> log; sleep 8; echo end $$ >> log"] }
@[default_target] lean_lib Crash
@[default_target] lean_lib Fine
@[default_target] target all : Unit := do slow.fetch
