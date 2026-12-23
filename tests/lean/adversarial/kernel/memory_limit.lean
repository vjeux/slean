/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR31): `lean -M`, the most memory the process may
hold in MiB, stops a kernel check past it with the kernel's `excessiveMemory`, and the interpreter by
ending the process; within it everything is as without the option. The output is reference Lean's.
-/

#eval show IO Unit from do
  IO.FS.writeFile "memory_limit_child.lean"
    "theorem t : (List.range 100).length = 100 := rfl
theorem u : (List.range 60).length = 60 := by decide
"
  IO.FS.writeFile "memory_limit_child_eval.lean"
    "#eval (List.range 100000).foldl (fun a b => a + b % 7) 0
"
  for file in ["memory_limit_child.lean", "memory_limit_child_eval.lean"] do
    for limit in ["1", "1000000"] do
      let o ← IO.Process.output {
        cmd := (← IO.appPath).toString
        args := #["-M", limit, file]
      }
      IO.println s!"{file}, -M {limit}: exit code {o.exitCode}\n{o.stdout}{o.stderr}"
    IO.FS.removeFile file
