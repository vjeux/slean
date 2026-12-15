import Lean

/-!
Elaborates a Lean file command by command and prints the heartbeats (small allocations) each
command took on this thread, one `line heartbeats` pair per command. Running it with two
interpreters (`cargo xtask ir-heartbeats`) checks that they allocate the same, which
`maxHeartbeats` limits depend on. Elaboration is synchronous (`Elab.async false`) so that all of a
command's work counts on this thread.
-/

open Lean Elab

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "usage: HbDriver FILE")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := ({} : Options).setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx
  if messages.hasErrors then
    for msg in messages.toList do
      IO.eprintln (← msg.toString)
    return 1
  let commandState := Command.mkState env messages opts
  let loop : Frontend.FrontendM Unit := do
    repeat
      let pos := (← get).parserState.pos
      let h0 ← IO.getNumHeartbeats
      let done ← Frontend.processCommand
      let h1 ← IO.getNumHeartbeats
      IO.println s!"{(inputCtx.fileMap.toPosition pos).line} {h1 - h0}"
      if done then break
  discard <| (loop.run { inputCtx }).run { commandState, parserState, cmdPos := parserState.pos }
  return 0
