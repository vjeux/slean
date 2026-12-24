/-! The program of a module that imports the library's: it returns `value 0`, 2. -/
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := ".lake/build/bin/Main" }
  unless out.exitCode == 2 do throw (.userError s!"it returns {out.exitCode}")
