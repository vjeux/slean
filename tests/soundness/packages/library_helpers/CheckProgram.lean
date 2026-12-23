/-! The executable of `lake build`: the library's own string. -/
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := ".lake/build/bin/says" }
  unless out.stdout == "OK\n" do throw (.userError s!"it says {repr out.stdout}")
