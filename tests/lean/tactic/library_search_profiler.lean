/-!
spec 022 FR13: `exact?`'s search runs under Lean's `profileitM` category
`librarySearch` (`Lean/Meta/Tactic/LibrarySearch.lean`, `librarySearch'`). A child process runs
`exact?` with `-Dprofiler=true`; the `librarySearch` category of its cumulative profiling times is
Lean's. Before, slean reported the search under `tactic execution` instead.
-/

def dir : System.FilePath := "library_search_profiler_dir"

def child : String :=
  "example (a b : Nat) : a + b = b + a := by exact?\n"

/-- A category line of the cumulative block is `\t<category> <time>`. -/
def category? (l : String) : Option String :=
  if l.startsWith "\t" then
    match ((l.splitOn "\t").getD 1 "").splitOn " " |>.reverse with
    | _ :: rest@(_ :: _) => some (" ".intercalate rest.reverse)
    | _ => none
  else none

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let src := dir / "Child.lean"
  IO.FS.writeFile src child
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-Dprofiler=true", "-Dprofiler.threshold=0", src.toString]
  }
  IO.println s!"exit {out.exitCode}"
  let lines := (out.stdout ++ "\n" ++ out.stderr).splitOn "\n"
  let block := lines.dropWhile (· != "cumulative profiling times:")
  for c in block.filterMap category? do
    if c.startsWith "librarySearch" then
      IO.println c
