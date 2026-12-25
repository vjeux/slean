import Lean
/-!
`cargo xtask import-plans` (spec 044 FR22): one process that goes through a plan, a line at a time.

    lean --run answers.lean PLAN VERSIONS

- `put HOW K DIR M`: the files of the module `C.M` in its version `K`, those of `VERSIONS/K`, come into `DIR`.
- `drop DIR M`: they go.
- `path DIR …`: the search path, behind the toolchain's own.
- `turn LINK DIR`: `LINK`, which is a link, is one to `DIR` from now on.
- `ask … | …`: an import, or several at once, each for an environment that's asked (`answer`). Its answer is printed under the
  number of the line and its own.

The last line is `through`.
-/

open Lean System

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

/-- What becomes of an environment when it was asked: it's `dropped`, and the files stay mapped; it's `freed`, and they don't;
or it's `leaked`, as `lean` itself imports. -/
inductive End where | dropped | freed | leaked
  deriving BEq

/-- One import: `LEVEL INITIALIZERS END M[:all][:meta][:priv] …`. -/
structure Ask where
  imports : Array Import
  level : OLeanLevel
  /-- Whether the modules' initializers run, for what they register and for the attributes. -/
  initializers : Bool
  «end» : End

def import_ (w : String) : Import :=
  let flags := (w.splitOn ":").drop 1
  { module := `C ++ (w.takeWhile (· != ':')).toString.toName, importAll := flags.contains "all"
    isExported := !flags.contains "priv", isMeta := flags.contains "meta" }

def ask (s : String) : Option Ask :=
  match words s with
  | level :: initializers :: «end» :: modules => some {
      imports := (modules.map import_).toArray
      level := match level with
        | "exported" => .exported
        | "server" => .server
        | _ => .private
      initializers := initializers == "1"
      «end» := match «end» with
        | "freed" => .freed
        | "leaked" => .leaked
        | _ => .dropped }
  | _ => none

/-- What a file says that has these imports: its tokens and macros, an instance, `simp`'s lemmas, the kernel's and the compiler's
answers, and errors for what isn't there. -/
def text := "
#eval a
#eval b
#eval d
#eval n
#eval (num% : Nat)
#eval (inferInstance : K).k
#eval usesPriv 1
#print a
#print hid
example : hid + 0 = hid := by simp
#print axioms a_eq
#print E
#print n_a
#eval i2
#eval i.get
#check_failure (rfl : a = 10)
#check_failure (by decide : a < 15)
"

def messagesOf (env : Environment) : IO (List String) := do
  let s ← Elab.IO.processCommands (Parser.mkInputContext text "<text>") {} (Elab.Command.mkState env {} {})
  s.commandState.messages.toList.mapM (·.toString)

unsafe def answer (q : Ask) : IO String := do
  let out ← IO.mkRef ""
  -- (each further line of an answer is indented too)
  let say (s : String) : IO Unit := out.modify (· ++ "  " ++ s.replace "\n" "\n    " ++ "\n")
  try
    if q.initializers then enableInitializersExecution
    let env ← importModules q.imports {} (leakEnv := q.end == .leaked) (loadExts := q.initializers) (level := q.level)
    say s!"{env.header.moduleNames.size} modules"
    for m in env.header.modules do
      if m.module.getRoot == `C then
        say s!"{m.module}: all {m.importAll}, exported {m.isExported}, data {m.hasData}"
    let hidden := mkPrivateNameCore `C.A `priv
    for c in [`a, `hid, `a_eq, `theK, `hid_simp, `E.e0, `E.e1, `E.f, hidden, `usesPriv, `b, `b_nat, `d, `d2, `i, `i2, `n, `n_a] do
      let some info := env.find? c | say s!"{c}: none"
      say s!"{c}: {info.isTheorem} {info.isAxiom} {info.type} := {(info.value? (allowOpaque := true)).map toString}"
      match Kernel.whnf env {} (mkConst c) with
      | .ok e => say s!"  is {e}"
      | .error _ => say "  is an error"
    for c in [`a, `hid, `b, `d, `d2, `n, `i2, hidden] do
      match env.evalConst Nat {} c with
      | .ok v => say s!"{c} runs: {v}"
      | .error e => say s!"{c} doesn't run: {e}"
    say s!"a's documentation: {← findDocString? env `a}"
    if q.initializers then (← messagesOf env).forM say
    if q.end == .freed then env.freeRegions
  catch e => say s!"error: {e}"
  out.get

/-- The file `src` takes the place of `dst`, whose bytes nobody writes: a new file; one with a time that all have (`timed`); or the
same file as when this version was here last (`again`), of which `kept` is another name. -/
def put (how : String) (src dst kept : FilePath) : IO Unit := do
  let new := dst.addExtension "new"
  if how == "again" then
    unless ← kept.pathExists do IO.FS.writeBinFile kept (← IO.FS.readBinFile src)
    IO.FS.hardLink kept new
  else
    IO.FS.writeBinFile new (← IO.FS.readBinFile src)
  if how == "timed" then
    discard <| IO.Process.run { cmd := "touch", args := #["-t", "202311142213.20", new.toString] }
  IO.FS.rename new dst
  -- (where both are names of one file, a rename does nothing)
  if ← new.pathExists then IO.FS.removeFile new

/-- The files of the module `C.m` in the directory `dir`. -/
def filesOf (dir : FilePath) (m : String) : IO (Array IO.FS.DirEntry) :=
  return (← dir.readDir).filter (·.fileName.startsWith (m ++ "."))

unsafe def main (args : List String) : IO Unit := do
  let [plan, versions] := args | throw (.userError "answers.lean PLAN VERSIONS")
  let sysroot ← findSysroot
  IO.FS.createDirAll "kept"
  for (line, i) in (← IO.FS.lines plan).zipIdx 1 do
    match words line with
    | ["put", how, k, dir, m] =>
      let dir : FilePath := dir
      IO.FS.createDirAll (dir / "C")
      for f in ← filesOf (FilePath.mk versions / k) m do
        put how f.path (dir / "C" / f.fileName) (FilePath.mk "kept" / s!"{dir}.{k}.{f.fileName}")
    | ["drop", dir, m] => for f in ← filesOf (FilePath.mk dir / "C") m do IO.FS.removeFile f.path
    | "path" :: dirs => initSearchPath sysroot (dirs.map FilePath.mk)
    | ["turn", link, dir] => discard <| IO.Process.run { cmd := "ln", args := #["-sfn", dir, link] }
    | "ask" :: asks =>
      let asks := (((" ".intercalate asks).splitOn "|").filterMap ask).zipIdx
      let answers ← asks.mapM fun (q, k) => return (k, ← IO.asTask (prio := .dedicated) (answer q))
      for (k, t) in answers do IO.println s!"{i}.{k}\n{(← IO.ofExcept t.get).trimAsciiEnd}"
    | _ => pure ()
  -- (all is printed: a process that crashes later on has answered)
  IO.println "through"
  (← IO.getStdout).flush
