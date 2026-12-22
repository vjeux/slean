/-! spec 045 FR12: a command is parsed after the one before it has ended. The parsers of `Parsers.lean` read what that
one made: a constant, an environment extension's state, a reference, a file. Each command waits before it makes it, so a
parse made earlier would be of another state. -/

def dir : System.FilePath := "parsers_read_the_state_dir"

def reference := "initialize count : IO.Ref Nat ← IO.mkRef 0
"

def parsers := "import Lean
import Reference
open Lean Parser Elab Command

/-- A parser that reads the parser's context, with nothing to print. -/
def reading (f : ParserContext → ParserState → ParserState) : Parser := { fn := f }
@[combinator_parenthesizer reading] def reading.parenthesizer (_ : ParserContext → ParserState → ParserState) :
    PrettyPrinter.Parenthesizer := pure ()
@[combinator_formatter reading] def reading.formatter (_ : ParserContext → ParserState → ParserState) :
    PrettyPrinter.Formatter := pure ()

def check (ok : Bool) (what : String) (s : ParserState) : ParserState := if ok then s else s.mkUnexpectedError what

/-- `ready x`, where the environment has a constant `Ready`. -/
@[command_parser] def readyCmd := leading_parser
  \"ready \" >> reading (fun c s => check (c.env.contains `Ready) \"no constant Ready\" s) >> ident
@[command_elab readyCmd] def elabReady : CommandElab := fun _ => logInfo \"ready\"

/-- `take x ..`, with as many names as `arity` says. -/
initialize arity : SimplePersistentEnvExtension Nat Nat ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ n => n, addImportedFn := fun _ => 1 }
@[command_parser] def takeCmd := leading_parser
  \"take \" >> reading fun c s => (List.range (arity.getState c.env)).foldl (fun s _ => ident.fn c s) s
@[command_elab takeCmd] def elabTake : CommandElab := fun stx => logInfo m!\"take {stx.getArgs.size - 1}\"

unsafe def runIOUnsafe (x : IO Bool) : Bool := match unsafeBaseIO x.toBaseIO with | .ok b => b | .error _ => false
@[implemented_by runIOUnsafe] opaque runIO (x : IO Bool) : Bool

/-- `counted x`, where `count` is 5. -/
@[command_parser] def countedCmd := leading_parser
  \"counted \" >> reading (fun c s => check (runIO do let _ := c; return (← count.get) == 5) \"another count\" s) >> ident
@[command_elab countedCmd] def elabCounted : CommandElab := fun _ => logInfo \"counted\"

/-- `written x`, where there is a file `written.txt`. -/
@[command_parser] def writtenCmd := leading_parser
  \"written \" >> reading (fun c s => check (runIO do let _ := c; (System.FilePath.mk \"written.txt\").pathExists) \"no file\" s) >> ident
@[command_elab writtenCmd] def elabWritten : CommandElab := fun _ => logInfo \"written\"

/-- `wait_and c`: `c`, after a while. -/
elab \"wait_and \" c:command : command => do IO.sleep 300; elabCommand c
elab \"set_arity \" n:num : command => modifyEnv (arity.addEntry · n.getNat)
"

def use := "import Parsers

ready before
wait_and theorem Ready : True := trivial
ready after

wait_and set_arity 2
take a b
wait_and set_arity 3
take a b c

counted before
wait_and #eval count.set 5
counted after

written before
wait_and #eval IO.FS.writeFile \"written.txt\" \"\"
written after
"

/-- `lean args` in `dir`: its exit code and output. -/
def lean (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, cwd := dir, env := #[("LEAN_PATH", some ".")] }
  IO.println s!"{args[0]!}: {out.exitCode}\n{out.stdout}{out.stderr}"

#eval show IO Unit from do
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  for (name, text) in [("Reference", reference), ("Parsers", parsers), ("Use", use)] do
    IO.FS.writeFile (dir / s!"{name}.lean") text
  lean #["Reference.lean", "-o", "Reference.olean"]
  lean #["Parsers.lean", "-o", "Parsers.olean"]
  lean #["Use.lean"]
  IO.FS.removeDirAll dir
