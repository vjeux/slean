import Lean
open Lean Elab

/-!
Prints the heartbeats of every top-level command of a Lean file, for slean's oracle
(`cargo xtask oracle heartbeats`): one line `<line> <command kind> <heartbeats>` per command,
where heartbeats are the difference of `IO.getNumHeartbeats` around one call of
`Lean.Elab.Frontend.processCommand` (parsing and elaborating the command), then the file's
messages. `Elab.async` is off, so that every command is elaborated on this thread, whose counter
`IO.getNumHeartbeats` reads. Between the two reads the driver does nothing but that call: the
state reference is made before, so that the interpreter running the driver adds nothing.

Run with `lean --run heartbeat-driver.lean <file.lean>` (`LEAN_PATH` for the file's imports).
-/

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args
    | IO.eprintln "usage: lean --run heartbeat-driver.lean <file.lean>"; return 2
  -- The toolchain of the running binary (`<sysroot>/bin/lean`), without running `lean` again.
  let some sysroot := (← IO.appDir).parent
    | IO.eprintln "no toolchain directory above the running binary"; return 2
  initSearchPath sysroot
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Elab.async.set {} false
  -- `leakEnv := true` as `lean file.lean` imports (the path that uses import images).
  let (env, messages) ← processHeader header opts messages inputCtx (leakEnv := true)
  for m in messages.reportedPlusUnreported.toList do
    IO.print (← m.toString (includeEndPos := true))
  let ctx : Frontend.Context := { inputCtx }
  let mut s : Frontend.State :=
    { commandState := Command.mkState env messages opts, parserState, cmdPos := parserState.pos }
  let mut done := false
  while !done do
    let r ← IO.mkRef s
    let h0 ← IO.getNumHeartbeats
    let d ← ReaderT.run (ReaderT.run Frontend.processCommand ctx) r
    let h1 ← IO.getNumHeartbeats
    s ← r.get
    done := d
    let cmd := s.commands.back?.getD Syntax.missing
    let line := (inputCtx.fileMap.toPosition (cmd.getPos?.getD s.cmdPos)).line
    IO.println s!"{line} {cmd.getKind} {h1 - h0}"
    -- The command's messages: logged directly, or in the snapshot trees of its tasks.
    for m in s.commandState.messages.reportedPlusUnreported.toList do
      IO.print (← m.toString (includeEndPos := true))
    for t in s.commandState.snapshotTasks do
      for snap in t.task.get.getAll do
        for m in snap.diagnostics.msgLog.reportedPlusUnreported.toList do
          IO.print (← m.toString (includeEndPos := true))
    s := { s with commandState := { s.commandState with messages := {}, snapshotTasks := #[] } }
  return 0
