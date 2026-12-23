/-!
spec 001 FR11: `Inhabited (WithRpcRef α)`, a derived instance of a parametric type, in a compiled
program: its default is a reference to `α`'s default. slean's called itself without end ("Stack
overflow detected"), which only compiled code reached: `#eval` runs the instance's IR. The program
is compiled with `lean -c` and `leanc` and run in a child process.
-/

def prog : String := "import Lean\nopen Lean Server\n\n@[noinline, nospecialize] def dflt (α : Type) [Inhabited α] : α := default\n\ndef main : IO Unit := do\n  IO.println s!\"{(dflt (WithRpcRef Nat)).val} {(dflt (WithRpcRef (Array Nat))).val.size}\"\n"

#eval show IO Unit from do
  IO.FS.writeFile "rpc_ref_default_prog.lean" prog
  let lean ← IO.appPath
  let some bin := lean.parent | throw <| .userError "no toolchain bin directory"
  let compile ← IO.Process.output {
    cmd := lean.toString
    args := #["-c", "rpc_ref_default_prog.c", "rpc_ref_default_prog.lean"]
  }
  IO.println s!"lean -c: exit code {compile.exitCode}"
  let link ← IO.Process.output {
    cmd := (bin / "leanc").toString
    args := #["-o", "rpc_ref_default_prog", "rpc_ref_default_prog.c"]
  }
  IO.println s!"leanc: exit code {link.exitCode}"
  let run ← IO.Process.output { cmd := "./rpc_ref_default_prog" }
  IO.print run.stdout
  IO.println s!"run: exit code {run.exitCode}"
