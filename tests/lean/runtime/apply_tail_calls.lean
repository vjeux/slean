/-!
spec 010 FR60: closures that call each other through `lean_apply_2` in tail position run in
constant stack space in compiled code, as Lean's do. An `Async` loop's iterations are such
closures (`for` over a range in `Async`, the shape of Lean's tests/compile_bench/select.lean): the
program below runs 6,000,000 of them, compiled with `lean -c` and `leanc -O3` and run in a child
process. While slean's `lean_apply_2` called a closure's code as a function that may unwind, each
call stayed on the stack (~190 bytes an iteration) until Lean's 1 GiB stack overflowed ("Stack
overflow detected. Aborting."); Lean's tail calls run the loop in constant space.
-/

def prog : String := "import Std.Async\nopen Std Async\n\ndef loop (n : Nat) : Async Nat := do\n  let mut acc := 0\n  for i in *...n do\n    acc := acc + (← (pure i : Async Nat))\n  return acc\n\ndef main : IO Unit := do\n  IO.println (← (loop 6000000).block)\n"

#eval show IO Unit from do
  IO.FS.writeFile "apply_tail_calls_prog.lean" prog
  let lean ← IO.appPath
  let some bin := lean.parent | throw <| .userError "no toolchain bin directory"
  let compile ← IO.Process.output {
    cmd := lean.toString
    args := #["-c", "apply_tail_calls_prog.c", "apply_tail_calls_prog.lean"]
  }
  IO.println s!"lean -c: exit code {compile.exitCode}"
  let link ← IO.Process.output {
    cmd := (bin / "leanc").toString
    -- optimized, as Lake builds an executable (`buildType := .release`)
    args := #["-O3", "-DNDEBUG", "-o", "apply_tail_calls_prog", "apply_tail_calls_prog.c"]
  }
  IO.println s!"leanc: exit code {link.exitCode}"
  let run ← IO.Process.output { cmd := "./apply_tail_calls_prog" }
  IO.print run.stdout
  IO.println s!"run: exit code {run.exitCode}"
