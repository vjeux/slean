import Lean.Elab.Command

run_cmd
  let r ← IO.Process.output { cmd := ".lake/build/bin/says" }
  unless r.exitCode == 0 do throwError "{r.stdout}{r.stderr}"
