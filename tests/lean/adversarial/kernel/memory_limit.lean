/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR31): `lean -M`, the most memory the process may
hold in MiB, stops a kernel check past it with the kernel's `excessiveMemory`, and one within it is
as without the option. The output is reference Lean's.
-/

#eval show IO Unit from do
  IO.FS.writeFile "memory_limit_child.lean"
    "theorem t : (List.range 60).length = 60 := rfl
theorem u : (List.range 60).length = 60 := by decide
"
  for limit in ["1", "1000000"] do
    let o ← IO.Process.output {
      cmd := (← IO.appPath).toString
      args := #["-M", limit, "memory_limit_child.lean"]
    }
    IO.println s!"-M {limit}: exit code {o.exitCode}\n{o.stdout}{o.stderr}"
