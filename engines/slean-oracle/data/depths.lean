import Lean
open Lean Elab Command

/-!
How deep Lean's recursion goes in each command of a file, for slean's oracle (`cargo xtask oracle depths`): a line
`depth of <line> <command kind>: <depth>` per command, the smallest `maxRecDepth` with which the command doesn't come to that
limit, or 0 where 1000 isn't enough.

Run with `lean --run depths.lean <file.lean> [<what it printed before>]` (`LEAN_PATH` for the file's imports). With what
it printed before, each command is tried with that number and with one less, and others only where that isn't it; and the
commands that aren't there are left out. Without, the ones after `enoughOfAFile` are, as the last line says then.

Each command runs with the greatest limit first. What it needs of the environment that is made once, equations and the
like (`realizeConst`), is there then for the others: a run with too small a limit leaves the failure behind instead.
-/

/-- The state after `cmd` with the limit `limit`, `none` if an exception ends it. -/
def after (input : Parser.InputContext) (cmd : Syntax) (s : Command.State) (limit : Nat) : IO (Option Command.State) := do
  let scopes := s.scopes.modifyHead fun scope => { scope with opts := maxRecDepth.set scope.opts limit }
  let ctx : Command.Context :=
    { fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none, cmdPos := cmd.getPos?.getD 0 }
  let ran ← (((elabCommandTopLevel cmd).run ctx).run { s with messages := {}, scopes, maxRecDepth := limit }).toIO'
  return match ran with
    | .ok (_, s) => some s
    | .error _ => none

/-- The smallest number above `lo` that is enough, `hi` being one. -/
partial def smallest (enough : Nat → IO Bool) (lo hi : Nat) : IO Nat := do
  if hi ≤ lo + 1 then return hi
  let mid := (lo + hi) / 2
  if ← enough mid then smallest enough lo mid else smallest enough mid hi

def most := 1000

/-- How many heartbeats a file may take: one to five minutes, but the same commands on each machine. -/
def enoughOfAFile := 500 * 1000 * 1000

unsafe def main (args : List String) : IO UInt32 := do
  let file :: before := args
    | IO.eprintln "usage: lean --run depths.lean <file.lean> [<what it printed before>]"; return 2
  -- (among what the commands print themselves)
  let mark := "depth of "
  let before ← before.mapM fun (f : String) => return (← IO.FS.lines f).filter (·.contains mark)
  let some sysroot := (← IO.appDir).parent
    | IO.eprintln "no toolchain directory above the running binary"; return 2
  initSearchPath sysroot
  enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, parser, messages) ← Parser.parseHeader input
  let opts := Elab.async.set {} false
  let (env, messages) ← processHeader header opts messages input (leakEnv := true)
  if messages.hasErrors then
    IO.eprintln "the header has errors"; return 1
  let mut s := Command.mkState env {} opts
  let mut parser := parser
  let mut n := 0
  repeat
    let scope := s.scopes.head!
    let (cmd, next, _) := Parser.parseCommand input
      { env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } parser {}
    parser := next
    if Parser.isTerminalCommand cmd then break
    let now := s
    let isEnough (s? : Option Command.State) : IO Bool := do
      let some s := s? | return false
      let said ← s.messages.toList.mapM (·.data.toString)
      return !said.any fun m => (m.splitOn "maximum recursion depth has been reached").length > 1
    let enough (limit : Nat) : IO Bool := do isEnough (← after input cmd now limit)
    let last? ← after input cmd now most
    let known := (before.head? >>= (·[n]?)) >>= fun l => (l.splitOn ": ").getLast? >>= String.toNat?
    let depth ←
      if !(← isEnough last?) then pure 0
      else if let some k := known.filter (· > 0) then
        if !(← enough k) then smallest enough k most
        else if k = 1 then pure k -- (0 is no limit)
        else if ← enough (k - 1) then smallest enough 0 (k - 1)
        else pure k
      else
        let usual := maxRecDepth.defValue
        if ← enough usual then smallest enough 0 usual else smallest enough usual most
    IO.println s!"{mark}{(input.fileMap.toPosition (cmd.getPos?.getD 0)).line} {cmd.getKind}: {depth}"
    (← IO.getStdout).flush
    n := n + 1
    if before.any (n ≥ ·.size) then return 0
    if before.isEmpty && (← IO.getNumHeartbeats) > enoughOfAFile then
      IO.println "(the rest is left out)"
      return 0
    if let some last := last? then
      let own := maxRecDepth.get scope.opts
      let scopes := last.scopes.modifyHead fun scope => { scope with opts := maxRecDepth.set scope.opts own }
      s := { last with scopes, messages := {}, maxRecDepth := own }
  return 0
