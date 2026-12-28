import Lean
open Lean Elab

/-!
For slean's oracle (`cargo xtask oracle freed`): elaborates a file in an environment that this program imports itself, frees that one, and elaborates the
file once more. It has to say the same both times: prints that it does, or the first message that's another one.

Run with `lean --run freed.lean <file.lean> <directory with the library's .olean files>`.
-/

/-- The first of the constants `cs` that this Lean's module `m` has, private there or not: a later one is what an older Lean has in its place. -/
elab "ref% " m:ident cs:ident+ : term => do
  let env ← getEnv
  let its := cs.flatMap fun c => #[mkPrivateNameCore m.getId c.getId, c.getId]
  let some c := its.find? env.contains | throwError "none of {cs} is there"
  return mkConst c

/-- `act`, if this Lean has the module `m`: an older one keeps nothing there. -/
elab "with% " m:ident act:term : term => do
  let act ← if (← getEnv).header.moduleNames.contains m.getId then pure act else `(pure ())
  Term.elabTerm act (some (mkApp (mkConst ``IO) (mkConst ``Unit)))

/-- Lean's library keeps these for the process, with terms and names of the environment for which they were made: whoever frees that has to let go of them,
with stock Lean, too. -/
def forgetTables : IO Unit := do
  (ref% Lean.Meta.Tactic.LibrarySearch Lean.Meta.LibrarySearch.ext).set none
  (ref% Lean.Meta.Tactic.LibrarySearch Lean.Meta.LibrarySearch.starLemmasExt).set none
  (ref% Lean.Meta.Tactic.Rewrites Lean.Meta.Rewrites.ext).set none
  (ref% Lean.LibrarySuggestions.SineQuaNon Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggersRef).set none
  (ref% Lean.LibrarySuggestions.SymbolFrequency Lean.LibrarySuggestions.importedRelevantConstantsRef
    Lean.LibrarySuggestions.localSymbolFrequencyMapRef).set none
  (ref% Lean.LibrarySuggestions.SymbolFrequency Lean.LibrarySuggestions.symbolFrequencyMapRef).set none
  with% Lean.Elab.Tactic.VCGen.RIntroAttr
    (ref% Lean.Elab.Tactic.VCGen.RIntroAttr Lean.Elab.Tactic.VCGen.builtinRIntroEntries).set {}

/-- Waits until no other thread of this process is at work: a task lets go of what it holds after others have its result, and whoever frees that
meanwhile takes it away from under the task, with stock Lean, too. Linux says of each thread whether it sleeps, and how often it has gone to sleep.
Where it says the same twice, and nobody but this thread was awake either time, all the others slept in between. -/
def allDone : IO Unit := do
  let look : IO (Option (List (String × List String))) := do
    let mut asleep := []
    let mut awake := 0
    for thread in ← System.FilePath.readDir "/proc/self/task" do
      -- (one that has ended meanwhile was awake)
      let says ← try IO.FS.readFile (thread.path / "status") catch _ => return none
      let its := (says.splitOn "\n").filter fun line => line.startsWith "State:" || (line.splitOn "ctxt_switches").length > 1
      if its.any (·.startsWith "State:\tS") then
        asleep := (thread.fileName, its) :: asleep
      else
        awake := awake + 1
    return if awake == 1 then some asleep else none
  repeat
    if let some before ← look then
      if (← look) == some before then
        return
    IO.sleep 1

/-- Whether what was freed, of the `n` modules that were read from `library`, can't be read any more. That's what slean does under
`SLEAN_DEBUG=freed-gone`; without it a run would ask nothing, as whoever still goes there finds what was there. (By what Linux says of the mapped
files. A module whose address was taken lies in none, and a few files are read by others than the environment, too.) -/
def gone (library : String) (n : Nat) : IO Bool := do
  if (← IO.getEnv "SLEAN_DEBUG") != some "freed-gone" then
    return true
  let has (line word : String) := (line.splitOn word).length > 1
  let its := (← IO.FS.realPath library).toString
  let maps := (← IO.FS.readFile "/proc/self/maps").splitOn "\n"
  return n ≤ 2 * (maps.filter fun line => has line its && has line " ---p ").length

/-- What `text` says, how many modules its environment has, and that. (The number is made here, not where it's used: Lean's compiler would do that
behind the free, where the names can't be read any more.) -/
@[noinline] unsafe def said (text file : String) : IO (Array String × Nat × Environment) := do
  let context := Parser.mkInputContext text file
  let (header, state, messages) ← Parser.parseHeader context
  -- (it counts for the next import alone)
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages context
  let s ← IO.processCommands context state (Command.mkState env messages {})
  let mut says := #[]
  -- (the header's aren't among the commands')
  for m in messages.toList ++ s.commandState.messages.toList do
    says := says.push (← m.toString)
  return (says, env.header.moduleNames.size, env)

unsafe def main (args : List String) : IO UInt32 := do
  let [file, library] := args
    | IO.eprintln "usage: lean --run freed.lean <file.lean> <library>"; return 2
  let text ← IO.FS.readFile file
  searchPathRef.set [library]
  let (first, n) ← do
    let (says, n, env) ← said text file
    forgetTables
    allDone
    env.freeRegions
    pure (says, n)
  unless ← gone library n do
    IO.println "what was freed can still be read"
    return 1
  let (second, _) ← said text file
  if first == second then
    IO.println "the same"
  else
    let different := (first.zip second).find? fun (a, b) => a != b
    IO.println s!"{first.size} messages before, {second.size} after: {different}"
  return 0
