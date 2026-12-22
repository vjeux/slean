import Lean.Elab.Command
-- Built after the program `fits`, whose answers must be the definitions'.
run_cmd
  let r ← IO.Process.output { cmd := ".lake/build/bin/fits" }
  unless r.exitCode == 0 do throwError "{r.stdout}{r.stderr}"
