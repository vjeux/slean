/-!
spec 025 FR11: grind's ports run under Lean's `profileitM` categories. A child process runs
`grind` with `-Dprofiler=true`; the grind and sym categories of its cumulative profiling times
(their names: the times vary) are Lean's, `grind mark subsingleton` (`markNestedSubsingletons`,
which grind's preprocessor runs on every fact) included.
-/

def dir : System.FilePath := "grind_profiler_categories_dir"

def child : String :=
  "example (f : Nat → Nat) (a b : Nat) (h : a = b) (p : f a = 1) : f b = 1 := by grind\n\
   example (xs : List Nat) (h : xs ≠ []) : 0 < xs.length := by grind\n\
   example (x : Nat) (h : (if 0 < x then x else 1) = 0) : False := by grind\n"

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
    args := #["-Dprofiler=true", src.toString]
  }
  IO.println s!"exit {out.exitCode}"
  let lines := (out.stdout ++ "\n" ++ out.stderr).splitOn "\n"
  let block := lines.dropWhile (· != "cumulative profiling times:")
  for c in block.filterMap category? do
    if c.startsWith "grind" || c.startsWith "sym" then
      IO.println c
